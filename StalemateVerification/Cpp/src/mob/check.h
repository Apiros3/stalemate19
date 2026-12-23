#pragma once
#include <cstdint>
#include <algorithm>
#include <cstdlib>
namespace mobcheck {
using U = uint64_t;
static inline int first(U n) { return __builtin_ctzll(n); }
static inline int count(U n) { return __builtin_popcountll(n); }
static inline U bit(int n) { return U(1)<<n; }
enum Kind { Q,R,B,N,K,P };
struct Tables {
    // Indexed by men 0 queen, 1/2 rooks, 3/4 bishops, 5/6 knights, 7 king, 8..15 pawns.
    static constexpr int type[16]={Q,R,R,B,B,N,N,K,P,P,P,P,P,P,P,P};
    static constexpr int home[16]={59,56,63,58,61,57,62,60,48,49,50,51,52,53,54,55};
    uint8_t dist[6][64][64];
    U between[64][64]{};
    Tables(){
        for(int i=0;i<64;i++) for(int j=0;j<64;j++){
            int x=j%8-i%8, y=j/8-i/8, a=std::abs(x), b=std::abs(y);
            bool r=(a==0||b==0), q=r||a==b;
            dist[Q][i][j]=q?1:2;
            dist[R][i][j]=r?1:2;
            dist[B][i][j]=a==b?1:((a+b)%2?50:2);
            dist[N][i][j]=a*b==2?1:50;
            dist[K][i][j]=std::max(a,b);
            dist[P][i][j]=(y<0&&a<=b)?b-((i/8==6 && a<=b-2)?1:0):50;
            if(i==j){for(auto &d:dist)d[i][j]=0;}
            else if(q){
                int step=(x>0)-(x<0)+8*((y>0)-(y<0));
                for(int z=i+step;z!=j;z+=step) between[i][j]|=bit(z);
            }
        }
        for(int k=0;k<64;k++)for(int i=0;i<64;i++)for(int j=0;j<64;j++){
            auto &d=dist[N]; if(d[i][k]+d[k][j]<d[i][j])d[i][j]=d[i][k]+d[k][j];
        }
    }
};
inline const Tables tables{};
}
