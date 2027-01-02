#pragma once
#include "liste.hpp"
using Act=K4System::ActionData;
struct Stats{
    U sum=0;
    u64 count=0,lower=0,upper=0,admit=0,fix=0,work=0,order=0;
    int maxN=0,maxM=0,maxR=0,maxK=0;
    void add(const Stats& b){
        count+=b.count;lower+=b.lower;upper+=b.upper;admit+=b.admit;fix+=b.fix;
        assert(!__builtin_add_overflow(work,b.work,&work));
        maxN=max(maxN,b.maxN);maxM=max(maxM,b.maxM);maxR=max(maxR,b.maxR);maxK=max(maxK,b.maxK);
    }
    void output(ostream& o)const{
        o<<count<<" "<<lower<<" "<<upper<<" "<<admit<<" "<<fix<<" "<<work
            <<" "<<maxN<<" "<<maxM<<" "<<maxR<<" "<<maxK;
    }
};
struct Task{
    Base b{};vector<Auto> elem;bool full;
    int k; Stats st;
    vector<Lift> ls;
    vector<Act> stabilizer;
    vector<u64> weights;
    void init(const Parent& in,int h,int last){
        b.init(in,h);k=last;
        Key key={in.order,in.id};
        auto it=table.find(key);
        full=it==table.end()||(b.d==4&&b.t>=8&&ord.at(key)<=1536);
        if(full){
            auto gs=aut_matrices(b.d,in.q);
            elem.reserve(gs.size());
            for(auto& g:gs)elem.push_back(b.make(g,1));
            st.order=elem.size();
        }else{
            for(auto& [w,g]:it->second){
                elem.push_back(b.make(g,w));st.order+=w;
            }
        }
        assert(st.order && st.order==aut_order(b.d,in.q));
        assert(count_if(elem.begin(),elem.end(),[](auto& g){return g.identity&&g.weight==1;})==1);
        assert(elem.size()<=20160);
    }
    // Compare in upper kernel coordinates. Take orbit minima only when
    // the whole group is available, never with weighted representatives.
    bool get_stab(const Layer& u,const Piv<u32>& coordinates,const u32* row,const u32* chi){
        stabilizer.clear();weights.clear();
        Piv<u32> sub;
        for(int i=0;i<k;i++)sub.add(chi[i],unit(i));
        assert(sub.rank==k);
        for(auto& g:ls){
            Matrix Q{};u32 images[4]={};bool stable=true;
            for(int i=0;i<k;i++){
                u32 y=images[i]=u.imagePair(g,chi[i]),z=sub.project(y);
                if(y){stable=false;if(!full)break;}
                BITS(s,z)Q.col[loBit(s)]|=unit(i);
            }
            if(!stable){
                if(!full)continue;
                for(int i=0;i<k;i++)images[i]=coordinates.coords(images[i]);
                for(int i=0;i<k;i++){
                    int j=i;
                    for(int l=i+1;l<k;l++)if(loBit(images[l])<loBit(images[j]))j=l;
                    swap(images[i],images[j]);u32 pivot=images[i]&-images[i];
                    for(int l=0;l<k;l++)if(l!=i&&(images[l]&pivot))images[l]^=images[i];
                }
                if(lexicographical_compare(images,images+k,row,row+k))return false;
                continue;
            }
            Act act{g.a->identity,g.a->G,g.a->H,g.R,g.inv,Q,Q.inverse(k),{}};
            copy_n(g.a->sym,b.D,act.sym);
            stabilizer.push_back(act);weights.push_back(g.a->weight);
        }
        assert(!stabilizer.empty());
        return true;
    }
    void visit(const u32* r){
        st.count++;
        Layer u(b,r);ls.clear();
        for(const auto& g:elem){
            Lift f{};
            int a=u.image(g,f,full);
            if(a<0)return;
            if(!a)ls.push_back(f);
        }
        st.lower++;
        auto upper=u.possible();int t=upper.size();
        st.maxK=max(st.maxK,t);
        if(t<k)return;
        Piv<u32> coordinates;assert(t<32);
        for(int i=0;i<t;i++)coordinates.add(upper[i].chi,unit(i));
        assert(coordinates.rank==t);
        subspaces(t,k,0,gaussian(t,k),1,[&](const u32* row){
            u32 chi[4]={},alt[4]={};
            for(int i=0;i<k;i++)BITS(a,row[i]){
                auto v=upper[loBit(a)];chi[i]^=v.chi;alt[i]^=v.alt;
            }
            if(!get_stab(u,coordinates,row,chi))return;
            st.upper++;
            K4System sys;
            sys.init(u,k,chi,alt);
            if(!sys.prepare())return;
            st.admit++;U total=0;
            auto add=[&](int i,u64 w){
                EffResult z=eval_effective(sys,stabilizer[i]);st.fix++;
                increment(total,z.count,w);
                assert(!__builtin_add_overflow(st.work,z.work,&st.work));
                st.maxN=max(st.maxN,z.n_raw);st.maxR=max(st.maxR,z.r_raw);
                st.maxM=max(st.maxM,z.m_raw);
            };
            if(full)byClass(stabilizer.size(),b.d,[&](int i){return stabilizer[i].G;},add);
            else for(size_t i=0;i<stabilizer.size();i++)add(i,weights[i]);
            if(full){
                u64 o=stabilizer.size();assert(st.order%o==0&&total%o==0);
                assert(!__builtin_mul_overflow(total/o,U(st.order),&total));
            }
            increment(st.sum,total);
        });
    }
};
constexpr u64 step=4096;
void four(const Profile& a,const string& prefix){
    prepare(a.d);
    auto jobs=slices(a,step);int z=jobs.size();
    string path="work/"+prefix+a.name;
    auto begin=omp_get_wtime();clock_t before=clock();
    vector<Stats> results(z);
    int nr=0;
    #pragma omp parallel for schedule(dynamic,1)
    for(int i=0;i<z;i++){

        auto& job=jobs[i];Task task;
        task.init(*job.in,(a.name[2]-'0'),(a.name[3]-'0'));
        subspaces(job.in->t,(a.name[2]-'0'),job.start,job.end,1,[&](auto r){task.visit(r);});
        auto& r=results[i];r=task.st;
        assert(r.count==job.end-job.start);
        #pragma omp atomic
        nr++;
    }
    assert(nr==z);
    ofstream parts(path+".parents");assert(parts);
    Stats all;
    for(int i=0;i<z;){
        auto p=jobs[i].in;U val=0;u64 cnt=0,o=results[i].order;
        while(i<z&&jobs[i].in==p){
            auto& r=results[i];all.add(r);assert(r.order==o);
            cnt+=r.count;increment(val,r.sum);i++;
        }
        assert(cnt==gaussian(p->t,(a.name[2]-'0')));
        if(val%o){cerr<<a.name<<" id="<<p->id<<" "<<decimal(val)<<" / "<<o<<endl;abort();}
        parts<<p->id<<" "<<decimal(val/o)<<" "<<o<<" "<<cnt<<"\n";
        increment(all.sum,val/o);
    }
    parts.close();assert(parts);
    if(a.ref!="-")assert(a.ref==decimal(all.sum));
    double wall=omp_get_wtime()-begin,used=double(clock()-before)/CLOCKS_PER_SEC;
    rusage ru{};getrusage(RUSAGE_SELF,&ru);
    ostringstream s;s<<a.name<<" "<<decimal(all.sum)<<" "<<a.ref<<" "<<z<<" ";
    all.output(s);
    s<<" "<<fixed<<setprecision(6)<<used<<" "<<wall<<" "<<ru.ru_maxrss<<" "<<nr<<"\n";
    ofstream out(path+".txt");out<<s.str();out.close();assert(out);
    cout<<s.str()<<flush;
}
