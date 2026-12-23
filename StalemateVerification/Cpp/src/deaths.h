#pragma once
#include "survive.h"
#include <cstring>
#include <cstdint>

// Price the movements of a missing victim, including any compulsory survivor
// detours.  The return value is paid ONCE.  An output entry is charged ONCE
// PER CAPTURE on the corresponding square, always with distinct victims.
// Choices of identity and of temporary departures by same-square survivors
// are relaxed independently across captures. The sentinel 99 means impossible
// in this budget. No surviving promoted pawn is represented in this routine.
inline int deaths(int *dest,int castle,int spare,std::uint8_t *costs) {
    using namespace survivor_filter;
    static const Geometry geom;
    const Test test{geom,dest,castle,castle==1?0x90:castle==2?0x11:0};
    std::memset(costs,99,64);
    if(spare<0) return 99;
    Bits occupied=0,homePawns=0;
    int moving=0,home=0,missing=0;
    for(int i=0;i<16;++i) {
        if(dest[i]<0) { missing|=1<<i; continue; }
        const int s=dest[i],id=test.identity(i);
        if(s>=64||(occupied&sq(s))||geom.empty[id].distance[s]>9) return 99;
        occupied|=sq(s);
        if(origin[id]!=s) moving|=1<<i;
        else if(i>=8) homePawns|=sq(s);
        else home|=1<<i;
    }
    const int forced=home&(castle==1?0x60:castle==2?0x0e:0);
    moving|=forced;
    home^=forced;
    int base=99,extra=0;
    do {
        const int charged=2*__builtin_popcount(extra|forced);
        if(charged<=spare) {
            const Bits fixed=homePawns|(home&~extra&~test.castleMen);
            int needed=charged;
            while(needed<=spare&&!test.trySet(occupied,moving|extra,fixed,needed-charged))
                ++needed;
            if(needed<=spare) {
                base=std::min(base,needed);
                const int room=spare-needed;
                for(int m=missing;m;m&=m-1) {
                    const int i=first(m),id=test.identity(i);
                    if(!room) {
                        costs[origin[id]]=0;
                        continue;
                    }
                    Bits obstacles=fixed;
                    if((test.castleMen&(1<<i))&&(home&~extra&16))
                        obstacles|=sq(origin[test.identity(4)]);
                    const auto &reach=geom.paths(id,obstacles);
                    // A captured pawn could promote then move as an officer.
                    // Its first five moves suffice only for the promotion
                    // itself (included in reach). Relax every later death
                    // square to cost at most six when there is enough time.
                    // If en passant occurs the enemy lands one rank above
                    // the initial square, also cost 1 in this graph.
                    if(i>=8 && room>=6) {
                        for(int q=0;q<64;++q) if(!(obstacles&sq(q)))
                            costs[q]=std::min<int>(costs[q],std::min<int>(6,reach.distance[q]));
                    } else {
                        for(Bits b=reach.within[std::min(9,room)];b;b&=b-1) {
                            const int q=first(b);
                            costs[q]=std::min(costs[q],reach.distance[q]);
                        }
                    }
                }
            }
        }
        if(spare<2)break;
        extra=(extra-home)&home;
    } while(extra);
    return base;
}
