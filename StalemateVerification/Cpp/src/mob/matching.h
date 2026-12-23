#pragma once
#include "cover.h"
#include "../survive.h"
namespace mobmatch {
using namespace mobcover;
struct Candidate{
    unsigned tasks;
    unsigned man;
    U square;
    byte moves, x;
    bool opening,quiet,take;
};
struct Link{
    unsigned who;
    int cost;
};
struct Candidates{
    Candidate a[1200]; int n;
    void put(const Candidate& p){a[n++]=p;}
};
struct Solver{
    int wbudget,quiet,budget,dp;
    unsigned men=0;
    Link victims[64][9];int nvic[64]{};
    Candidates lists[24];
    unsigned pin[64]{},block[64]{};
    byte kind[64]{};
    int mandatory=0,all=0,steps=0;
    U empty,occ,escapes,forbidden=0;
    int Ksq;
    // reserve w for moved dead White units and q for Black noncaptures.
    // Black's opening necessarily costs one noncapture. An endpoint with a
    // plausible opening landing can use this free unit, otherwise reserve it.
    bool go(unsigned tasks,unsigned used,U placed,int w,int q,int b,bool opened){
        if(q<!opened||q+w<dp)return false;
        if(!tasks||++steps>50000)return true;
        int idx=-1,best=100000;
        unsigned compulsory=tasks&((1u<<mandatory)-1);
        for(unsigned m=compulsory?compulsory:tasks;m;m&=m-1){
            int j=first(m);if(lists[j].n<best)idx=j,best=lists[j].n;
        }
        auto &l=lists[idx];
        for(int j=0;j<l.n;j++){
            const auto &a=l.a[j];
            if((used&a.man)||(placed&a.square)||b<a.moves)continue;
            int nb=b-a.moves;
            unsigned next=tasks&~a.tasks;
            if(count(next&priced)>nb)continue;
            if(!a.moves){
                if(go(next,used|a.man,placed|a.square,w,q,nb,opened))return true;
                continue;
            }
            if(a.quiet&&q>0&&(q>1||opened||a.opening)){
                if(go(next,used|a.man,placed|a.square,w,q-1,nb,opened||a.opening))return true;
            }
            if(!a.take)continue;
            for(int i=0;i<nvic[a.x];i++){
                auto z=victims[a.x][i];if(z.cost>w||(z.who&used))continue;
                if(go(next,used|a.man|z.who,placed|a.square,w-z.cost,q,nb,opened))return true;
            }
        }
        return false;
    }
    unsigned priced=0;
    void generate(int x,int cap){
        unsigned atk[6];
        atk[R]=extract(db.slide[x][0].get(occ),escapes)<<mandatory;
        atk[B]=extract(db.slide[x][1].get(occ),escapes)<<mandatory;
        atk[Q]=atk[R]|atk[B];
        atk[N]=extract(db.knight[x],escapes)<<mandatory;
        atk[P]=extract(db.pawn[x],escapes)<<mandatory;
        atk[K]=extract(db.around[x],escapes)<<mandatory;
        auto make=[&](int m,int t,int d,bool take,bool quiet,bool op){
            if(d>budget||(db.checks[x][t]&bit(Ksq)))return;
            unsigned mask=atk[t]|block[x];
            if(!t||t==kind[x])mask|=pin[x];
            if(!mask||d+count(priced&~mask)>budget)return;
            if(d>0&&(!quiet||(!op&&cap<=1))&&(!take||!nvic[x]))return;
            Candidate a{mask,1u<<m,bit(x),byte(d),byte(x),op,quiet,take};
            for(unsigned u=mask;u;u&=u-1)lists[first(u)].put(a);
        };
        for(int m=0;m<16;m++){
            int t=Tables::type[m],h=Tables::home[m];
            int d=tables.dist[t][h][x];
            if(m==1)d=std::min<int>(d,tables.dist[R][59][x]);
            if(m==2)d=std::min<int>(d,tables.dist[R][61][x]);
            if(m==7)for(int s:{58,62})d=std::min<int>(d,tables.dist[K][s][x]);
            if(t==P){
                if(x<8||x>=56)continue;
                int dy=6-x/8,dx=std::abs(x%8-h%8);
                make(m,t,d,dy>=1&&!(dx==0&&dy==1),dy>dx,d==1&&dx==0);
            }else make(m,t,d,true,true,t==N&&d==1);
        }
        if(budget>=5)for(int t:{Q,R,B,N})make(16,t,5,true,true,false);
    }
    bool run(const int*d,int castle,int spare,int freeWhite,U pins,U blocks,int drops,int near,int moves){
        Ksq=d[4];U white=0,pawns=0,fixed=0;
        int h=0;
        for(int i=0;i<16;i++){
            if(d[i]<0){h++;continue;}
            white|=bit(d[i]&63);
            if(i>=8&&d[i]<64)pawns|=bit(d[i]);
            if(d[i]==i&&(i>=8||(spare<2&&i!=0&&i!=4&&i!=7)))fixed|=bit(i);
        }
        budget=moves-drops-near;
        quiet=moves-h;
        if(quiet<1||freeWhite<0||budget<0)return false;
        wbudget=freeWhite;dp=drops;
        static const survivor_filter::Geometry geom;
        for(int i=0,id=17;i<16;i++)if(d[i]<0){
            int p=castle==1&&i==7?17:castle==2&&!i?19:i;
            auto &r=geom.paths(p,fixed);
            for(int x=0;x<64;x++){
                int c=r.distance[x];
                if(i>=8)c=std::min(6,c);
                if(c<=freeWhite)victims[x][nvic[x]++]={1u<<id,c};
            }
            id++;
        }
        escapes=db.around[Ksq]&~white;
        occ=(white|blocks)&~bit(Ksq);
        empty=~white;
        if(white&blocks)return false;
        // A White pawn can capture along its pin line, and an unpinnable
        // pawn can capture either way. No Black endpoint may permit this.
        for(U s=pawns;s;s&=s-1){
            int y=first(s);
            bool possible=!(tables.between[Ksq][y]&occ)&&
               (db.through[Ksq][y]&db.slide[y][db.alignKind[Ksq][y]==B].get(occ)&~white);
            for(int j:{y+7,y+9})if(j<64&&std::abs(j%8-y%8)==1){
                if(!possible||(db.alignKind[Ksq][y]==B&&std::abs(j%8-Ksq%8)==std::abs(j/8-Ksq/8)))forbidden|=bit(j);
            }
        }
        if(blocks&forbidden)return false;
        empty&=~forbidden;
        for(U a=blocks;a;a&=a-1){
            int x=first(a);block[x]=1u<<mandatory++;
            if(x<48)priced|=block[x];
        }
        for(U a=pins;a;a&=a-1){
            int y=first(a),t=db.alignKind[Ksq][y];
            U gap=tables.between[Ksq][y];
            if(!t||(gap&occ))return false;
            empty&=~gap;
            U ray=db.through[Ksq][y]&db.slide[y][t-R].get(occ)&empty;
            if(!ray)return false;
            if(!(ray&(blocks|0xffff000000000000ULL)))priced|=1u<<mandatory;
            for(U s=ray;s;s&=s-1){
                int x=first(s);kind[x]=t;pin[x]=1u<<mandatory;
            }
            mandatory++;
        }
        all=mandatory+count(escapes);for(int i=0;i<all;i++)lists[i].n=0;
        for(U s=empty;s;s&=s-1)generate(first(s),quiet);
        for(int i=0;i<all;i++)if(!lists[i].n)return false;
        return go((1u<<all)-1,0,0,freeWhite,quiet,budget,false);
    }
};
}
inline bool matching(const int *d,int castle,int spare,int freeWhite,uint64_t pins,uint64_t blocks,int drops,int near,int moves){
    mobmatch::Solver s;
    return s.run(d,castle,spare,freeWhite,pins,blocks,drops,near,moves);
}
