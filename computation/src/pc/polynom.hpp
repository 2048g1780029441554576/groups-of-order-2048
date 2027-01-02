#pragma once
struct Poly{
    int n,m;u64 constant=0;
    u64 single[64]{},edge[64][64],near[64]{};
    explicit Poly(int x,int y):n(x),m(y){assert(x<64&&y<=48);}
    // Freie Belegung einer Knotenüberdeckung. Die verbleibenden
    // Gleichungen sind linear und werden gemeinsam gelöst.
    U split(u64 cover)const{
        u64 left=(two(n)-1)^cover;U total=0;
        for(u64 set=cover;;set=(set-1)&cover){
            u64 c=constant;
            LOOP(a,set){
                int i=low(a);c^=single[i];
                LOOP(b,near[i]&a)c^=edge[i][low(b)];
            }
            u64 rows[64]={};int free=0;
            LOOP(a,left){
                int i=low(a);u64 q=single[i];
                LOOP(b,near[i]&set)q^=edge[i][low(b)];
                while(q&&rows[low(q)])q^=rows[low(q)];
                if(q)rows[low(q)]=q;
                else free++;
            }
            while(c&&rows[low(c)])c^=rows[low(c)];
            if(!c)total+=big(free);
            if(!set)break;
        }
        return total;
    }
    // Charakterwert mit symmetrischer Polarmatrix. Ein hyperbolisches
    // Paar (i,j) trägt 2*(-1)^((a+u.x)(b+v.x)) bei.
    static __int128 character(u64* mat,u64 linear,bool sign,int n){
        int pairs=0;u64 rest=two(n)-1;
        while(rest){
            int i=low(rest);rest^=two(i);
            u64 u=mat[i];
            if(!u){
                if(two(i)&linear)return 0;
                continue;
            }
            int j=low(u);u^=two(j);rest^=two(j);
            u64 v=mat[j]^two(i);pairs++;
            bool a=linear&two(i),b=linear&two(j);sign^=a&&b;
            if(a)linear^=v;
            if(b)linear^=u;
            linear^=u&v;
            LOOP(x,u)mat[low(x)]^=v^two(i);
            LOOP(x,v)mat[low(x)]^=u^two(j);
        }
        __int128 w=__int128(1)<<(n-pairs);
        return sign?-w:w;
    }
    U fourier()const{
        u64 rows[64][64],lin[64]={};
        for(int s=0;s<m;s++)fill_n(rows[s],n,0);
        for(int i=0;i<n;i++){
            LOOP(a,single[i])lin[low(a)]|=two(i);
            LOOP(v,near[i]){
                int j=low(v);
                LOOP(a,edge[i][j])rows[low(a)][i]|=two(j);
            }
        }
        __int128 sum=big(n);u64 mat[64],v[64]={},b=0;bool sign=0;
        for(u64 c=1;c<two(m);c++){
            int t=low(c);
            sign^=bool(constant&two(t));b^=lin[t];
            for(int i=0;i<n;i++)mat[i]=(v[i]^=rows[t][i]);
            sum+=character(mat,b,sign,n);
        }
        assert(sum>=0&&!(sum&(two(m)-1)));
        return U(sum)>>m;
    }
};
