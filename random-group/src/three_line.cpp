// Three layers, last one of dimension 1. Without arguments: fixed point weights for the pairs (d,e)
// on standard input. With arguments: the solution with a given number.
#include "core/line_moments.hpp"
using namespace Line;

// The affine piece chosen so far is ker(P) minus ker(P,anchor).
// As long as no 1 has been chosen it is ker(P).
z weight(Quot& q, Eq p, z anchor){
    auto evaluate=[&](Eq eq){
        q.prefix=eq;q.store.clear();
        auto v=q.value();
        assert(!v.b);
        return v.a;
    };
    z w=evaluate(p);
    if(anchor){
        p.add(anchor);
        z other=evaluate(p);assert(w>=other);w-=other;
    }
    return w;
}
void expand(Quot& q,z index){
    Eq p;z anchor=0,all=weight(q,p,0);
    assert(index<all);
    vector<w> forms;
    for(int j=0;j<q.r;j++){
        w row=0;
        for(int i=0;i<q.D;i++){
            z x=p.rem(q.rows[1<<j][i]);
            if(!x)continue;
            if(anchor&&x==p.rem(anchor)){row|=w(1)<<i;continue;}
            Eq zero=p;zero.add(x);
            z w0=weight(q,zero,anchor);assert(w0<=all);
            if(index<w0){p=zero;all=w0;}
            else{
                row|=w(1)<<i;
                all-=w0;index-=w0;
                if(!anchor)anchor=x;
                else p.add(x^anchor);
            }
        }
        forms.push_back(row);
    }
    assert(anchor&&p.rank+1==q.n&&all==weight(q,p,anchor)&&index<all);
    cout<<str(all)<<" "<<str(index);
    for(w f:forms)cout<<" "<<f;
    cout<<endl;
}
int main(int argc,char**argv){
    assert(argc==1 || argc==8);modules();
    if(argc==1){
        readgl();
        int d,e;
        while(cin>>d>>e){
            for(int r=1;r<=min(e,d+1);r++)for(char tag:{'B','G','P'}){
                if(r>d&&tag!='P')continue;
                Support s(d,e,r,tag);
                auto moves=s.moves();z order=0;
                for(auto& a:moves)plusEq(order,a.weight);
                for(auto a:moves){
                    Quot q(s,a);auto c=q.value();
                    assert(!c.b);
                    if(c.a)cout<<d<<" "<<e<<" "<<r<<" "<<tag<<" "<<str(order)<<" "
                           <<str(a.weight)<<" "<<str(a.g)<<" "<<str(a.h)<<" "<<c<<"\n";
                }
            }
        }
        assert(cin.eof());
    }else{
        int d=stoi(argv[1]),e=stoi(argv[2]),r=stoi(argv[3]);
        Support s(d,e,r,argv[4][0]);
        Quot q(s,{parse128(argv[5]),parse128(argv[6]),1});
        expand(q,parse128(argv[7]));
    }
}
