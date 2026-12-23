#pragma once
#include <cstdint>
#include <algorithm>
#include <cstdlib>

// Necessary conditions on the surviving side's moves. Squares start at a1=0.
// Opposing men and captured friendly men are left off this board entirely.
namespace survivor_filter {
using Bits=std::uint64_t;
inline Bits sq(int s) { return Bits(1)<<s; }
inline int first(Bits x) { return __builtin_ctzll(x); }
enum Kind { rook, knight, bishop, queen, king, pawn };
constexpr int piece[20]={rook,knight,bishop,queen,king,bishop,knight,rook,
  pawn,pawn,pawn,pawn,pawn,pawn,pawn,pawn,king,rook,king,rook};
constexpr int origin[20]={0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,6,5,2,3};
struct Reach {
    unsigned char distance[64];
    Bits within[10];
};
struct Geometry {
    Bits forward[6][64]{}, reverse[6][64]{}, through[64][64]{};
    Reach empty[20];
    void search(int id,Bits fixed,Reach &reach) const {
        std::fill_n(reach.distance,64,99);
        Bits front=sq(origin[id]), seen=front;
        reach.distance[origin[id]]=0;
        reach.within[0]=front;
        const int kind=piece[id];
        for(int n=1;n<=9;++n) {
            Bits fresh=0;
            while(front) {
                int here=first(front); front&=front-1;
                Bits options=forward[kind][here]&~(fixed|seen|fresh);
                while(options) {
                    int there=first(options); options&=options-1;
                    if(!(through[here][there]&fixed)) {
                        fresh|=sq(there);
                        reach.distance[there]=n;
                    }
                }
            }
            front=fresh;
            seen|=front;
            reach.within[n]=seen;
        }
    }
    Geometry() {
        for(int a=0;a<64;++a) for(int b=0;b<64;++b) if(a!=b) {
            const int x=std::abs(a%8-b%8),y=std::abs(a/8-b/8),z=std::max(x,y);
            if(x==y||x*y==0) {
                const int delta=(b-a)/z;
                for(int q=a+delta;q!=b;q+=delta) through[a][b]|=sq(q);
            }
            const bool move[6]={x*y==0, x*y==2, x==y, x*y==0||x==y, z==1,
                (x<=1&&b/8==a/8+1)||(a/8==1&&b==a+16)};
            for(int k=0;k<6;++k) if(move[k]) {
                forward[k][a]|=sq(b);
                reverse[k][b]|=sq(a);
            }
        }
        for(int id=0;id<20;++id) search(id,0,empty[id]);
    }
    // Blockers have only 16 possible squares. Cache a subset of such searches.
    const Reach &paths(int id,Bits fixed) const {
        if(!fixed||piece[id]==pawn) return empty[id];
        struct Entry { unsigned key; Reach reach; };
        static thread_local Entry cache[4096];
        const unsigned key=unsigned(fixed)*32+id;
        Entry &entry=cache[(key*2654435769u)>>20];
        if(entry.key!=key) {
            search(id,fixed,entry.reach);
            entry.key=key;
        }
        return entry.reach;
    }
};
struct Test {
    const Geometry &g;
    int *dest;
    int castle,castleMen;
    int identity(int i) const {
        if(castle==1&&(i==4||i==7)) return i==4?16:17;
        if(castle==2&&(i==4||i==0)) return i==4?18:19;
        return i;
    }
    // 'moving' includes non-castling moves of men returning to their origin.
    // 'fixed' consists of home pawns and officers that never moved.
    bool trySet(Bits occupied, int moving, Bits fixed, int left) const {
        if(left<0) return false;
        int cost[16];
        for(int m=moving;m;m&=m-1) {
            const int i=first(m),id=identity(i),s=dest[i],a=origin[id];
            const int base=g.empty[id].distance[s];
            if(base==0) { cost[i]=2; continue; } // already paid
            if((base==1&&!(g.through[a][s]&fixed))||i>=8) cost[i]=base;
            else {
                cost[i]=g.paths(id,fixed).distance[s];
                left-=cost[i]-base;
                if(left<0) return false;
            }
        }
        // Reverse the last non-castling move of one survivor at a time.
        // The predecessor and the traversed squares must be clear of all
        // survivors not yet peeled, because those men had already arrived.
        // Ignoring peeled pieces forever and reusing 'left' are relaxations.
        bool pending=castle!=0;
        while(moving||pending) {
            const int before=moving;
            if(pending&&!(moving&castleMen)) {
                Bits strip=0;
                for(int m=castleMen;m;m&=m-1) {
                    int i=first(m),a=origin[identity(i)];
                    if(dest[i]==a) strip|=sq(a);
                }
                if(!((occupied&~strip)&(castle==1?0xf0u:0x1fu))) {
                    occupied&=~strip;
                    pending=false;
                }
            }
            for(int m=moving;m;m&=m-1) {
                const int i=first(m),s=dest[i],id=identity(i);
                const int allowance=cost[i]+left;
                if(allowance==1) {
                    const int a=origin[id];
                    if((sq(a)|g.through[a][s])&occupied) continue;
                } else {
                    Bits pred=g.reverse[piece[id]][s]&~occupied;
                    if(!pred) continue;
                    pred&=g.paths(id,fixed).within[std::min(9,allowance-1)];
                    while(pred&&(g.through[first(pred)][s]&occupied)) pred&=pred-1;
                    if(!pred) continue;
                }
                occupied&=~sq(s);
                moving^=1<<i;
            }
            if(!moving&&!pending) return true;
            if(moving==before) return false;
        }
        return true;
    }
    bool run(int spare) const {
        if(spare<0) return false;
        Bits occupied=0,homePawns=0;
        int moving=0,home=0;
        for(int i=0;i<16;++i) if(dest[i]>=0) {
            const int s=dest[i],id=identity(i);
            if(s>=64||(occupied&sq(s))||g.empty[id].distance[s]>9) return false;
            occupied|=sq(s);
            if(origin[id]!=s) moving|=1<<i;
            else if(i>=8) homePawns|=sq(s);
            else home|=1<<i;
        }
        // Officers originally in the castling corridor must move out and
        // return if they are still there. The castling pair is different.
        const int forced=home&(castle==1?0x60:castle==2?0x0e:0);
        spare-=2*__builtin_popcount(forced);
        if(spare<0) return false;
        moving|=forced;
        home^=forced;
        int extra=0;
        do {
            const int left=spare-2*__builtin_popcount(extra);
            if(left>=0&&trySet(occupied,moving|extra,
                homePawns|(home&~extra&~castleMen),left)) return true;
            if(spare<2) break;
            extra=(extra-home)&home;
        } while(extra);
        return false;
    }
};
}
inline bool survives(int *dest,int castle,int spare) {
    static const survivor_filter::Geometry geometry;
    return survivor_filter::Test{geometry,dest,castle,
        castle==1?0x90:castle==2?0x11:0}.run(spare);
}
