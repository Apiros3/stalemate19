#pragma once
#include "cover.h"
namespace mobstrong{
using namespace mobcover;
constexpr unsigned promote=1u<<16, opening=1u<<17;
struct Metric {
    // Every move costs two, except arrivals on hypothetical unmoved captures
    // H which cost one. Before the first H arrival the cost is twice distance.
    // Afterwards each move costs at least one, the final non-H arrival two.
    struct Path {
        uint16_t improve[2][9]{};
        int base=0;
        int get(U H,int home)const{
            int i=0;
            while(H&improve[home][i])i++;
            return base-i;
        }
    }path[64][16];
    Metric(){
        for(int m=0;m<16;m++){
            int t=Tables::type[m];
            auto d=[&](int x){
                int q=tables.dist[t][Tables::home[m]][x];
                if(m==1)q=std::min<int>(q,tables.dist[R][59][x]);
                if(m==2)q=std::min<int>(q,tables.dist[R][61][x]);
                if(m==7)for(int h:{58,62})q=std::min<int>(q,1+tables.dist[K][h][x]);
                return q;
            };
            for(int x=0;x<64;x++){
                auto &p=path[x][m];p.base=2*d(x);
                if(p.base>18||(m>=8&&(x<8||x>=56))){p.base=100;continue;}
                for(int h=0;h<16;h++){
                    int v=2*d(h)-1+tables.dist[t][h][x];
                    for(int j=0;j<=1;j++)for(int i=0;i<p.base-v-1+j;i++)p.improve[j][i]|=bit(h);
                }
            }
        }
    }
};
inline const Metric metric{};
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
        int h=(H>>x)&1;
        for(int m=0;m<(pinKind?5:16);m++){
            int t=Tables::type[m];
            if(pinKind&&t!=Q&&t!=pinKind)continue;
            if constexpr(MODE==2)if(!attacks[t])continue;
            int c=metric.path[x][m].get(H,h);
            unsigned who=1u<<m;
            if(c>0&&(t==N||t==P))who|=opening;
            emit(who,c,t);
        }
        // At most one black man can promote before Black's tenth move.
        // His three initial pushes cannot reach H, hence price >=8.
        if(cap>=8)for(int t:{Q,R,B,N})if(!pinKind||t==Q||t==pinKind)emit(promote|opening,8,t);
    }
    bool finish(unsigned used,int mask,int left){
        if(!mask)return (used&opening)||left>=2;
        if(!built){
            built=true;
            for(U s=empty&db.rawAttackers[king];s;s&=s-1){
                int x=first(s);if(db.low[x]>maxExtra)continue;
                make<2>(x,0,nullptr,maxExtra);
            }
        }
        int j=first(mask);
        for(int z=0;z<len[j];z++){
            auto a=optional[j][z];
            if(a.value<=left&&!(a.men&used&~opening)&&finish(used|a.men,mask&~a.mask,left-a.value))return true;
        }
        return false;
    }
    bool search(int j,unsigned used,int mask,int left){
        if(j==ng)return finish(used,mask,left);
        auto &g=*order[j];
        int cap=left+g.price;
        for(int z=0;z<g.n;z++){
            auto a=g.op[z];
            if(a.value<=cap&&!(a.men&used&~opening)&&search(j+1,used|a.men,mask&~a.mask,cap-a.value))return true;
        }
        return false;
    }
    bool run(int k,U white,U pins,U blocks,int budget,U possibleH,int minHome,bool prepaid){
        H=possibleH;
        king=k;escapes=db.around[k]&~white;
        occ=(white|blocks)&~bit(k);empty=~(white|blocks);
        if(white&blocks)return false;
        int left=2*budget-minHome;
        // Charge at least the final non-home move of each mandatory man.
        int unpriced=2*count(blocks&0xffffffffffffULL);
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
                int x=first(shared),claim=x<48?2:0,cap=left+claim;
                make<1>(x,kind,&g,cap);
                if(ray&~shared){
                    Group p,h;p.init();h.init();
                    for(U r=ray&~shared;r;r&=r-1)make<1>(first(r),kind,&p,cap);
                    make<0>(x,0,&h,cap);
                    for(int a=0;a<p.n;a++)for(int b=0;b<h.n;b++){
                        auto s=p.op[a],q=h.op[b];
                        if(s.value+q.value<=cap&&!(s.men&q.men&~opening))g.append(s.men|q.men,s.value+q.value,s.mask|q.mask);
                    }
                }
                if(!add(g,claim))return false;
            }else{
                for(U r=ray;r;r&=r-1)make<1>(first(r),kind,&g,left);
                if(!add(g,0))return false;
            }
        }
        for(U u=blocks;u;u&=u-1){
            int x=first(u),claim=x<48?2:0;
            auto &g=groups[ng];g.init();
            make<0>(x,0,&g,left+claim);
            if(!add(g,claim))return false;
        }
        maxExtra=left;
        return search(0,prepaid?opening:0,(1<<count(escapes))-1,left);
    }
};
}
inline bool strong(int k,uint64_t white,uint64_t forcedPins,uint64_t blockers,int bbudget,uint64_t H,int minHome,bool prepaid=false){
    mobstrong::Solver solver;
    return solver.run(k,white|mobcheck::bit(k),forcedPins,blockers,bbudget,H,minHome,prepaid);
}
