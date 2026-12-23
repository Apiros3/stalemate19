#pragma once
#include "cover.h"
namespace mobdeath{
using namespace mobcover;
constexpr unsigned promote=1u<<16, opening=1u<<17;
constexpr unsigned opened1=1u<<18,identities=(1u<<17)-1;
struct Metric {
    // Shortest weighted distances on an otherwise empty board. Landing on a
    // possible victim's square costs the smaller of its approach cost and 2.
    // Quiet moves cost 2. White's unmoved survivors are permanent obstacles.
    int price[64][20];
    U fixed,charge[3];
    int limit;
    void visit(int m,int t,U bucket[32]){
        U seen=fixed;
        for(int c=0;c<=limit;c++){
            U wave=bucket[c]&~seen;
            while(wave){
                seen|=wave;
                U reach=0,quiet=0;
                for(U a=wave;a;a&=a-1){
                    int x=first(a);price[x][m]=c;
                    if(t==Q||t==R)reach|=db.slide[x][0].get(fixed);
                    if(t==Q||t==B)reach|=db.slide[x][1].get(fixed);
                    if(t==K)reach|=db.around[x];
                    if(t==N)reach|=db.knight[x];
                    if(t==P){
                        reach|=db.pawn[x];
                        quiet|=bit(x)>>8;
                        if(x/8==6&&!(bit(x-8)&fixed))quiet|=bit(x-16);
                    }
                }
                reach&=~seen;
                bucket[c+1]|=reach&charge[1];
                bucket[c+2]|=(reach&charge[2])|quiet;
                wave=reach&charge[0];
            }
        }
    }
    void init(int cap,const byte *cost,U immobile){
        std::memset(price,0x20,sizeof(price));
        limit=std::min(cap,27);
        fixed=immobile;
        for(auto &x:charge)x=0;
        for(int x=0;x<64;x++)charge[std::min<int>(2,cost[x])]|=bit(x);
        for(int m=0;m<16;m++){
            U bucket[32]{};
            bucket[0]=bit(Tables::home[m]);
            if(m==1)bucket[0]|=bit(59);
            if(m==2)bucket[0]|=bit(61);
            if(m==7)bucket[2]=bit(58)|bit(62);
            visit(m,Tables::type[m],bucket);
        }
        // At most one black pawn can promote in nine moves. Its promotion
        // may be the final move or be followed by additional officer moves.
        U promotion[32]{};
        for(int x=0;x<8;x++)for(int m=8;m<16;m++){
            if(price[x][m]<=limit)promotion[price[x][m]]|=bit(x);
            price[x][m]=99;
        }
        for(int t:{Q,R,B,N}){
            U bucket[32];
            std::memcpy(bucket,promotion,sizeof(bucket));
            visit(16+t,t,bucket);
        }
    }
};
struct Choice{
    unsigned men;
    byte value,mask;
};
struct Group{
    int n,price;
    Choice op[320];
    void init(){n=0;price=100;}
    void append(unsigned men,int val,int mask){
        op[n++]={men,byte(val),byte(mask)};
        if(price>val)price=val;
    }
    void merge(unsigned men,int val,int mask){
        for(int j=0;j<n;){
            auto a=op[j];
            if(a.men!=men){++j;continue;}
            if(a.value<=val&&!(mask&~a.mask))return;
            if(val<=a.value&&!(a.mask&~mask)){op[j]=op[--n];continue;}
            ++j;
        }
        append(men,val,mask);
    }
};
struct Solver{
    Metric metric;
    Group groups[16];
    Group *order[16];
    int ng=0;
    int king;
    U occ,escapes,empty,H;
    Choice optional[8][1200];int len[8]{};
    bool built=false;
    int maxExtra;
    // Emit reachable attackers of a particular kind at x. Opening flag can be
    // toggled only by a pawn or knight that actually moved.
    template<int MODE> inline void make(int x,int pinKind,Group *g,int cap){
        int attacks[6];
        attacks[R]=extract(db.slide[x][0].get(occ),escapes);
        attacks[B]=extract(db.slide[x][1].get(occ),escapes);
        attacks[Q]=attacks[R]|attacks[B];
        attacks[N]=extract(db.knight[x],escapes);
        attacks[P]=extract(db.pawn[x],escapes);
        attacks[K]=extract(db.around[x],escapes);
        U k=bit(king);
        auto emit=[&](unsigned who,int c,int t){
            if(c>cap||(db.checks[x][t]&k))return;
            if constexpr(MODE==2){
                for(unsigned u=attacks[t];u;u&=u-1){
                    int i=first(u);
                    optional[i][len[i]++]={who,byte(c),byte(attacks[t])};
                }
            }else if constexpr(MODE==1)g->merge(who,c,attacks[t]);
            else g->append(who,c,attacks[t]);
        };
        
        for(int m=0;m<(pinKind?5:16);m++){
            int t=Tables::type[m];
            if(pinKind&&t!=Q&&t!=pinKind)continue;
            if constexpr(MODE==2)if(!attacks[t])continue;
            int c=metric.price[x][m];
            unsigned who=1u<<m;
            if(c>0&&(t==N||t==P))who|=c==1?opened1:opening;
            emit(who,c,t);
        }
        if(cap>=3)for(int t:{Q,R,B,N})if(!pinKind||t==Q||t==pinKind)emit(promote|opening,metric.price[x][16+t],t);
    }
    bool finish(unsigned used,int mask,int left){
        if(!mask)return (used&opening)||left>=((used&opened1)?1:2);
        if(!built){
            built=true;
            for(U s=empty&db.rawAttackers[king];s;s&=s-1){
                int x=first(s);
                make<2>(x,0,nullptr,maxExtra);
            }
        }
        int j=first(mask);
        for(int z=0;z<len[j];z++){
            auto a=optional[j][z];
            if(a.value<=left&&!(a.men&used&identities)&&finish(used|a.men,mask&~a.mask,left-a.value))return true;
        }
        return false;
    }
    bool search(int j,unsigned used,int mask,int left){
        if(j==ng)return finish(used,mask,left);
        auto &g=*order[j];
        int cap=left+g.price;
        for(int z=0;z<g.n;z++){
            auto a=g.op[z];
            if(a.value<=cap&&!(a.men&used&identities)&&search(j+1,used|a.men,mask&~a.mask,cap-a.value))return true;
        }
        return false;
    }
    bool run(int k,U white,U pins,U blocks,int budget,const byte *costs,U fixed,bool prepaid){
        if(budget<0)return false;
        metric.init(budget,costs,fixed);
        king=k;escapes=db.around[k]&~white;
        occ=(white|blocks)&~bit(k);empty=~(white|blocks);
        if(white&blocks)return false;
        int left=budget;
        // Charge at least the final non-home move of each mandatory man.
        int unpriced=count(blocks&0xffffffffffffULL);
        left-=unpriced;
        if(left<0)return false;
        auto add=[&](Group &g,int claim){
            left-=g.price-claim;
            if(left<0)return false;
            int j=ng++;
            while(j>0&&order[j-1]->n>g.n){order[j]=order[j-1];j--;}
            order[j]=&g;
            return true;
        };
        for(U u=pins;u;u&=u-1){
            int y=first(u),kind=db.alignKind[k][y];U gap=tables.between[k][y];
            if(!kind||(gap&occ))return false;
            empty&=~gap;
            U ray=db.through[k][y]&db.slide[y][kind-R].get(occ)&~white;
            if(!ray)return false;
            U shared=ray&blocks;
            auto &g=groups[ng];g.init();
            if(shared){
                blocks^=shared;
                int x=first(shared),claim=x<48?1:0,cap=left+claim;
                make<1>(x,kind,&g,cap);
                if(ray&~shared){
                    Group p,h;p.init();h.init();
                    for(U r=ray&~shared;r;r&=r-1)make<1>(first(r),kind,&p,cap);
                    make<0>(x,0,&h,cap);
                    for(int a=0;a<p.n;a++)for(int b=0;b<h.n;b++){
                        auto s=p.op[a],q=h.op[b];
                        if(s.value+q.value<=cap&&!(s.men&q.men&identities))g.append(s.men|q.men,s.value+q.value,s.mask|q.mask);
                    }
                }
                if(!add(g,claim))return false;
            }else{
                for(U r=ray;r;r&=r-1)make<1>(first(r),kind,&g,left);
                if(!add(g,0))return false;
            }
        }
        for(U u=blocks;u;u&=u-1){
            int x=first(u),claim=x<48?1:0;
            auto &g=groups[ng];g.init();
            make<0>(x,0,&g,left+claim);
            if(!add(g,claim))return false;
        }
        maxExtra=left;
        return search(0,prepaid?opening:0,(1<<count(escapes))-1,left);
    }
};
}
inline bool captureCover(int k,uint64_t white,uint64_t forcedPins,uint64_t blockers,int fee,const uint8_t *costs,uint64_t fixed=0,bool prepaid=false){
    mobdeath::Solver solver;
    return solver.run(k,white|mobcheck::bit(k),forcedPins,blockers,fee,costs,fixed,prepaid);
}
