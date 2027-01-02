"""Run jobs in parallel as soon as the jobs they depend on are finished."""
import os,subprocess,sys,time
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
from pathlib import Path
from threading import Lock

WINDOWS=os.name=='nt'
W,L,B=Path('work'),Path('log'),Path('bin')
# Variables that would change what the C++ programs do. Never inherit them.
PRIVATE='CHAINS DIMS WEIT AUDIT QUER MON OMP_THREAD_LIMIT OMP_NUM_THREADS OMP_DYNAMIC OMP_NESTED'.split()

def write(path,data):Path(path).write_text(data)

class Scheduler:
    def __init__(self,threads):
        self.threads=threads
        self.jobs={};self.result={};self.active=set()
        self.lock=Lock();self.stop=False
        self.started=time.monotonic()
        self.env={k:v for k,v in os.environ.items() if k not in PRIVATE}
        self.env.update(OMP_DYNAMIC='FALSE',OMP_MAX_ACTIVE_LEVELS='1',OMP_WAIT_POLICY='PASSIVE',OMP_STACKSIZE='16M',
                        MALLOC_ARENA_MAX='2',LC_ALL='C',PYTHONDONTWRITEBYTECODE='1')
    def register(self,key,fn,requires=(),threads=1,priority=0):
        assert key not in self.jobs,key
        self.jobs[key]=(fn,tuple(requires),min(threads,self.threads),priority)
    def call(self,key,cmd,threads=1,env=None,out=None):
        """Run one program. Return the files with its output and its messages."""
        out=Path(out or L/(key+'.out'));err=L/(key+'.err')
        cmd=[str(c.resolve()) if isinstance(c,Path) else str(c) for c in cmd]
        with out.open('wb') as o,err.open('wb') as e:
            with self.lock:
                if self.stop:raise InterruptedError
                p=subprocess.Popen(cmd,stdin=subprocess.DEVNULL,stdout=o,stderr=e,env={**self.env,'OMP_NUM_THREADS':str(threads),**(env or {})})
                self.active.add(p)
            try:rc=p.wait()
            finally:
                with self.lock:self.active.discard(p)
        if rc:raise RuntimeError(f'{key} failed with code {rc}, see {err}\n'+err.read_text(errors='replace')[-700:])
        return out,err
    def run(self):
        plan=set(self.jobs);running={};free=self.threads
        q=ThreadPoolExecutor(self.threads)
        try:
            while plan or running:
                for key in sorted(plan,key=lambda k:(-self.jobs[k][3],k)):
                    fn,deps,n,_=self.jobs[key]
                    if n<=free and all(d in self.result for d in deps):
                        running[q.submit(fn,key,n)]=(key,n);plan.remove(key);free-=n
                if not running:raise RuntimeError(f'Dependency cycle: {sorted(plan)}')
                for f in wait(running,return_when=FIRST_COMPLETED)[0]:
                    key,n=running.pop(f);free+=n
                    self.result[key]=f.result()
                    if sys.stdout.isatty():print(f'\r{len(self.result)} of {len(self.jobs)} steps done ',end='',flush=True)
            if sys.stdout.isatty():print('\r'+' '*40+'\r',end='')
        finally:
            with self.lock:
                self.stop=True
                for p in self.active:p.kill()
            q.shutdown(wait=True)
