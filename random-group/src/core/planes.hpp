// Identity term for h=2. A lift modulo the translations has as many
// orbits as there are annihilating dual vectors. Sum over these first.
// Each dependent ordered pair of rows has a zero entry or equal entries.
U identityPlanes(const Data& p){
    int f=p.f,t=p.t;
    assert(f<=6&&t<=15&&p.d*p.e<32);
    SpanK<u32> image[64];
    u32 column[64][16]{};
    for(int i=0;i<t;i++){
        for(int j=0;j<p.d*p.e;j++)EACH(s,p.lift[i][j])column[b1(lo(s))][i]|=b1(j);
        for(u32 y=1;y<b1(f);y++){
            u32 u=y&(y-1);
            if(u)column[y][i]=column[u][i]^column[y^u][i];
            image[y].add(column[y][i]);
        }
    }
    auto ker=[&](int y){return b2(t-image[y].r);};
    U total=0;
    for(int r=0;r<=min(2,f);r++)spaces(f,r,[&](const u32* row){
        int a=r?row[0]:0,b=r==2?row[1]:0;
        auto s=image[a];
        if(b)for(int j=0;j<t;j++)s.add(column[b][j]);
        u64 pairs=b2(2*t-s.r)+2,bad=ker(a)+ker(b)+ker(a^b);
        assert(pairs>=bad);
        inc(total,pairs-bad,r==0?1:r==1?3:6);
    });
    assert(total%6==0);
    return total/6;
}
