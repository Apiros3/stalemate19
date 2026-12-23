#pragma once
#include "check.h"
#include <cstring>
#ifdef __BMI2__
#include <immintrin.h>
#endif

// A lower bound on Black's moves needed for White to be stalemated.
// White pawn captures already charged by callers must concern Black men
// no longer present. A surviving man is charged only its shortest distance
// to its final square. Overuse of identical men is deliberately permitted.
namespace mobcover {
using namespace mobcheck;
using byte=uint8_t;
inline unsigned extract(U x,U mask){
#ifdef __BMI2__
    return _pext_u64(x,mask);
#else
    unsigned v=0,j=1;
    for(;mask;mask&=mask-1,j+=j) if(x&(mask&-mask))v|=j;
    return v;
#endif
}
struct Slider{
    U mask,*lookup;
    U get(U occ)const{return lookup[extract(occ,mask)];}
};
struct Data {
    U storage[110000],around[64]{}, knight[64]{}, pawn[64]{}, through[64][64]{};
    U rawAttackers[64]{}, checks[64][6]{};
    byte price[64][6]{}, low[64]{}, alignKind[64][64]{};
    Slider slide[64][2]{};
    Data(){
        int n=0;
        for(int x=0;x<64;x++){
            for(int y=0;y<64;y++) if(x!=y){
                int a=std::abs(x%8-y%8),b=std::abs(x/8-y/8);
                if(std::max(a,b)==1) around[x]|=bit(y);
                if(a*b==2)knight[x]|=bit(y);
                if(x/8-y/8==1&&a==1)pawn[x]|=bit(y);
                if(!a||!b||a==b){
                    int d=(y-x)/std::max(a,b);
                    alignKind[x][y]=a==b?B:R;
                    for(int t=y+d;t>=0&&t<64&&std::abs(t%8-(t-d)%8)<=1;t+=d)through[x][y]|=bit(t);
                    if(through[x][y])slide[x][a==b].mask|=bit(y);
                }
            }
            checks[x][K]=around[x];checks[x][N]=knight[x];checks[x][P]=pawn[x];
            for(U u=around[x];u;u&=u-1){
                int y=first(u);checks[x][Q]|=bit(y);checks[x][alignKind[x][y]]|=bit(y);
            }
            for(int j=0;j<2;j++){
                auto &s=slide[x][j];s.lookup=storage+n;
                U m=s.mask,occ=0;
                do{
                    U v=0;
                    for(int y=0;y<64;y++)if(alignKind[x][y]==R+j&&!(tables.between[x][y]&occ))v|=bit(y);
                    storage[n++]=v;occ=(occ-m)&m;
                }while(occ);
            }
            auto &p=price[x];
            for(auto &z:p)z=9;
            for(int m=0;m<16;m++){
                int k=Tables::type[m];
                p[k]=std::min(p[k],tables.dist[k][Tables::home[m]][x]);
            }
            // Castling: charge its one move to the king, rooks may start on d8/f8.
            for(int r:{59,61})p[R]=std::min(p[R],tables.dist[R][r][x]);
            for(int k:{58,62})p[K]=std::min<int>(p[K],1+tables.dist[K][k][x]);
            if(x<8||x>=56)p[P]=9;
            // A promoted man has consumed at least five moves.
            for(int t:{Q,R,B,N})p[t]=std::min<int>(p[t],5);
            low[x]=*std::min_element(p,p+6);
        }
        for(int k=0;k<64;k++)for(int x=0;x<64;x++)if(around[k]&(slide[x][0].get(0)|slide[x][1].get(0)|knight[x]|around[x]))rawAttackers[k]|=bit(x);
    }
};
inline const Data db{};
struct Option{byte cover,cost;};
struct Group{
    Option op[64];int n;
    void add(int mask,int c){
        for(int j=0;j<n;){
            int z=op[j].cover,q=op[j].cost;
            if((mask&~z)==0&&q<=c)return;
            if((z&~mask)==0&&q>=c){op[j]=op[--n];continue;}
            ++j;
        }
        op[n++]={byte(mask),byte(c)};
    }
};
struct Solver{
    int king;
    U occ,escapes,empty;
    Group group[18];
    int ng=0;
    byte extra[256],memo[256];
    Option by[8][128];
    int len[8]{};
    // A slider/intervening black man may obstruct a distant check, so
    // only unavoidable checks are excluded. Defended squares are computed
    // after lifting the white king and including known compulsory blockers.
    template<bool optional> inline void options(int x,int pinKind,Group *g,int maxcost){
        auto &cost=db.price[x];
        U r=db.slide[x][0].get(occ)&escapes,b=db.slide[x][1].get(occ)&escapes;
        auto emit=[&](int t,U a){
            if(cost[t]>maxcost||(db.checks[x][t]&bit(king)))return;
            unsigned m=extract(a,escapes);
            if constexpr(optional){if(m)extra[m]=std::min(extra[m],cost[t]);}
            else g->add(m,cost[t]);
        };
        emit(Q,r|b);
        if(pinKind!=B)emit(R,r);
        if(pinKind!=R)emit(B,b);
        if(!pinKind){emit(N,db.knight[x]);emit(P,db.pawn[x]);emit(K,db.around[x]);}
    }
    int need(unsigned m){
        if(!m)return 0;
        if(memo[m]!=255)return memo[m];
        int i=first(m),v=20;
        for(int j=0;j<len[i];j++){
            auto a=by[i][j];
            if(a.cost<v)v=std::min(v,a.cost+need(m&~a.cover));
        }
        return memo[m]=v;
    }
    bool search(int j,unsigned m,int budget){
        if(!m)return true;
        if(j==ng)return need(m)<=budget;
        auto &g=group[j];
        for(int i=0;i<g.n;i++){
            auto a=g.op[i];
            if(a.cost<=budget&&search(j+1,m&~a.cover,budget-a.cost))return true;
        }
        return false;
    }
    bool run(int k,U white,U pins,U blocks,int budget){
        king=k;escapes=db.around[k]&~white;
        occ=(white|blocks)&~bit(k);empty=~(white|blocks);
        if(white&blocks)return false;
        for(U u=blocks;u;u&=u-1)budget-=db.low[first(u)];
        if(budget<0)return false;
        U hidden=0,mandatory=blocks;
        unsigned mask=(1u<<count(escapes))-1;
        auto add=[&](Group &g,int precharged){
            if(!g.n)return false;
            int c=10;unsigned common=mask;
            for(int i=0;i<g.n;i++){c=std::min(c,(int)g.op[i].cost);common&=g.op[i].cover;}
            budget-=c-precharged;
            if(budget<0)return false;
            mask&=~common;
            if(g.n>1){for(int j=0;j<g.n;j++)g.op[j].cost-=c;ng++;}
            return true;
        };
        for(U u=pins;u;u&=u-1){
            int y=first(u),kind=db.alignKind[k][y];
            U gap=tables.between[k][y];
            if(!kind||(gap&occ))return false;
            hidden|=gap;
            U ray=db.through[k][y]&db.slide[y][kind-R].get(occ)&~white;
            if(!ray)return false;
            U shared=ray&blocks;
            auto &g=group[ng];g.n=0;
            if(shared){
                int x=first(shared);mandatory^=shared;
                int cap=budget+db.low[x];
                options<false>(x,kind,&g,cap);
                if(ray&~shared){
                    Group p,h;p.n=h.n=0;
                    for(U r=ray&~shared;r;r&=r-1)options<false>(first(r),kind,&p,cap);
                    options<false>(x,0,&h,cap);
                    for(int a=0;a<p.n;a++)for(int b=0;b<h.n;b++)
                        if(p.op[a].cost+h.op[b].cost<=cap)g.add(p.op[a].cover|h.op[b].cover,p.op[a].cost+h.op[b].cost);
                }
                if(!add(g,db.low[x]))return false;
            }else{
                for(U r=ray;r;r&=r-1)options<false>(first(r),kind,&g,budget);
                if(!add(g,0))return false;
            }
        }
        for(U u=mandatory;u;u&=u-1){
            int x=first(u);
            auto &g=group[ng];g.n=0;
            options<false>(x,0,&g,budget+db.low[x]);
            if(!add(g,db.low[x]))return false;
        }
        if(!mask)return true;
        std::memset(extra,255,sizeof(extra));
        for(U u=db.rawAttackers[k]&empty&~hidden;u;u&=u-1){
            int x=first(u);
            if(db.low[x]<=budget)options<true>(x,0,nullptr,budget);
        }
        int limit=1<<count(escapes);
        for(int i=1;i<limit;i++)if(extra[i]<=budget){
            if(!extra[i])mask&=~i;
            else for(unsigned m=i;m;m&=m-1){
                int j=first(m);by[j][len[j]++]={byte(i),extra[i]};
            }
        }
        std::memset(memo,255,sizeof(memo));
        return search(0,mask,budget);
    }
};
}
inline bool cover(int k,uint64_t white,uint64_t forcedPins,uint64_t blockers,int bbudget){
    mobcover::Solver solver;
    return solver.run(k,white|mobcheck::bit(k),forcedPins,blockers,bbudget);
}
