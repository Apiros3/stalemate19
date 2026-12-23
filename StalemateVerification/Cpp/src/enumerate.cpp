#include <bits/stdc++.h>
#include "survive.h"
#include "mob/cover.h"
using namespace std;
using U=uint64_t;
inline U bit(int i){return U(1)<<i;}
inline int cnt(U i){return __builtin_popcountll(i);}
inline int lo(U i){return __builtin_ctzll(i);}
#define FOR(i,m) for(U i##mask=(m), i=0;i##mask&&(i=lo(i##mask),1);i##mask &=i##mask-1)
int file(int s){return s%8;} int row(int s){return s/8;}
int dx(int a,int b){return abs(file(a)-file(b));}
int dy(int a,int b){return abs(row(a)-row(b));}
int dist(int a,int b){return max(dx(a,b),dy(a,b));}
constexpr U A=0x101010101010101,F=A<<7;
U paw(U p){return ((p&~A)<<7)|((p&~F)<<9);}
enum{R,N,B,Q,K,T};
int type[]={R,N,B,Q,K,B,N,R};
U need[5][64],ray[64][64],line[64][64],pin[5][64],pg[64],dirs[64][8];
int d[5][64][64];
int moves=9,budget=9,pcmin=0,pcmax=9;
struct Start{
  U rest,req,extra;
  int act,nact;
};
vector<Start> starts[3][64][8];
int orig[3][8];
U reachsq[3][8][10];
void init(){
 for(int i=0;i<64;i++)for(int j=0;j<64;j++)if(i!=j){
 int x=dx(i,j),y=dy(i,j),z=max(x,y);
 bool diag=x==y,orth=!x||!y;
 for(int t:{R,B,Q,N,K}){
 bool ok=t==K?z==1:t==N?x*y==2:t==R?orth:t==B?diag:diag||orth;
 if(ok&&(t==N||z==1))need[t][i]|=bit(j);
 d[t][i][j]=ok?1:99;
 }
 if(diag||orth){
 int delta=(j-i)/z;
 for(int k=i+delta;k!=j;k+=delta)ray[i][j]|=bit(k);
 int beyond=j+delta;
 if(beyond>=0&&beyond<64&&dist(j,beyond)==1){
  pin[N][i]|=bit(j);pin[diag?R:B][i]|=bit(j);if(x)pg[i]|=bit(j);
  ray[i][j]|=bit(beyond);
  for(int k=beyond;k>=0&&k<64&&dist(k,k-delta)==1;k+=delta)line[i][j]|=bit(k);
 }
 }
 }
 for(int t=0;t<5;t++)for(int k=0;k<64;k++)for(int i=0;i<64;i++)for(int j=0;j<64;j++)d[t][i][j]=min(d[t][i][j],d[t][i][k]+d[t][k][j]);
 for(int c=0;c<3;c++){
  iota(orig[c],orig[c]+8,0);
  if(c==1)orig[c][4]=6,orig[c][7]=5;
  if(c==2)orig[c][4]=2,orig[c][0]=3;
  for(int i=0;i<8;i++)for(int w=1;w<=9;w++)for(int j=0;j<64;j++)if(d[type[i]][orig[c][i]][j]<=w&&orig[c][i]!=j)reachsq[c][i][w]|=bit(j);
  for(int k=0;k<64;k++)for(int m=0;m<256;m++)if(!(m&16)){
    U rest=bit(k);bool ok=true;int q=0;
    FOR(i,m){
      U b=bit(orig[c][i]);if(rest&b){ok=false;break;}rest|=b;
    }
    if(!ok)continue;
    U req=0,maybe=0;
    FOR(i,m){
      int j=orig[c][i],t=type[i];
      if((pin[t][k]&bit(j))&&!(ray[k][j]&rest))maybe|=bit(j);
      else req|=need[t][j];
    }
    req&=~rest;
    int act=239^m;
    for(int w=0;w<8;w++)if(cnt(req&255)<=w)starts[c][k][w].push_back({rest,req,maybe,act,cnt(act)});
  }
 }
}
struct State{
 U p;int c,k,missing,drops,nearby,wp;
};
int dst[16];
int promo=-1,pt,ps;
int counter=0;
long long stats[30];
constexpr U high=~0ULL<<48;
constexpr U mid=0xffff0000ULL;
constexpr U cheap=(1ULL<<16)|(1ULL<<19)|(1ULL<<23)|(1ULL<<24)|(1ULL<<25)|(1ULL<<27)|(1ULL<<30)|(1ULL<<31);
inline U getpin(int k,U cand,U occ){
 U out=0;FOR(i,cand)if(!(ray[k][i]&occ))out|=bit(i);
 return out;
}
bool print=false;
int dropcost[8][64], saved[8][64]; bool allowF;
void makecost(){
 for(int f=0;f<8;f++){
  int *dd=dropcost[f];fill(dd,dd+64,100);
  dd[f+8]=0;
  for(int i=16;i<64;i++){
    dd[i]=dd[i-8];
    int price=row(i)>=6?0:(row(i)<=3&&!(bit(i)&(cheap|(allowF?(bit(21)|bit(29)):0)))?2:1);
    if(file(i))dd[i]=min(dd[i],dd[i-9]+price);
    if(file(i)<7)dd[i]=min(dd[i],dd[i-7]+price);
  }
 }
}
// Check a choice of pawn pins and opposing blockers. Masks are indexed
// from a1 = bit 0. The side to be stalemated is always called White.
void plans(State&s,U occ,U req,U caps,int h,int w){
 int k=s.k,base=cnt(caps&~high)+s.drops;
 int nonhome=base,total=base+s.nearby+cnt(caps&mid&~cheap);
 int nh=max(0,h-w);
 if(nonhome+nh>budget||total>budget)return;
 U hide=0;
 FOR(i,req){
  U l=line[k][i];
  hide|=ray[k][i]&~l;
  if(l&caps)continue;
  if(l&(bit(59)|((dx(k,i)==dy(k,i))?(bit(58)|bit(61)):(bit(56)|bit(63)|bit(61)))))continue;
  total++;
  if(!(l&65535))nonhome++;
  if(!(l&~(mid&~cheap)))total++;
 }
 if(hide&caps||total>budget||nonhome+nh>budget)return;
 stats[19]++;
 int used=0;while(used<=w&&!survives(dst,s.c,used))++used;
 if(used>w||nonhome+max(0,h-w+used)>budget)return;
 if(!cover(k,occ,req,caps,budget-s.drops-s.nearby))return;
 stats[20]++;
 if(print) {
  for(int i=0;i<16;i++)cout<<(promo==i?64+pt*64+ps:dst[i])<<" ";
  cout<<s.c<<" "<<w<<" "<<req<<" "<<caps<<" "<<s.drops<<" "<<s.nearby<<" "<<used<<"\n";
 }
 stats[21+h]++;
}
// Enumerate, for every still-open front square, pin versus blockade.
void endpos(State &s,U occ,U pp,U blocked,int act,int w){
 stats[15]++;
 int h=s.missing+cnt(act),k=s.k; if(h>=budget)return;
 U p=s.p;
 U top=(p<<8)&~occ;
 if(h+cnt(blocked&~high)+s.drops-w>budget)return;
 stats[16]++;
 U req=0;
 if(pp){
  U bad=pp&~getpin(k,pp,occ);
  for(int i=0;i<8;i++)if(dst[i]>=0&&(bad&bit(dst[i]))&&(need[type[i]][dst[i]]&~occ))return;
  for(int i=0;i<8;i++)if(dst[i]>=0&&(pp&bit(dst[i]))&&(need[type[i]][dst[i]]&~occ))req|=bit(dst[i]);
 }
 if(promo>=0&&(need[pt][ps]&~occ)){
  if(!(getpin(k,pin[pt][k]&bit(ps),occ)))return;
  req|=bit(ps);
 }
 stats[17]++;
 U pot=getpin(k,p&pin[N][k],occ);
 U caps=top&~((pot&pg[k])<<8);
 if(caps&paw(p&~pot))return;
 int base=cnt(caps&~high)+s.drops;
 if(base+max(0,h-w)>budget||base+cnt(caps&mid&~cheap)>budget)return;
 stats[18]++;
 U choices=(top>>8)&pot&pg[k];
 for(U sub=choices;;sub=(sub-1)&choices){
  U blk=top&~(sub<<8);
  U danger=p&((~A&(blk>>7))|(~F&(blk>>9)));
  if(!(danger&~pot))plans(s,occ,req|sub|danger,blk,h,w);
  if(!sub)break;
 }
}
// 'act' indexes the still undecided officers. 'req' contains squares
// that must be occupied by friends. Resolve the lowest such bit first.
void pieces(State &s,U occ,U req,U maybe,U caps,U own,int act,int w){
 stats[7+min(7,w)]++;
 if(!w||!act){
  if(req)return;
  FOR(i,act)dst[i]=-1;endpos(s,occ,maybe,caps,act,w);return;
 }
 int k=s.k,c=s.c;
 int a=cnt(act),h=s.missing;
 int r=cnt(req),m=min(a,w);
 if(r>m||h+a-m>=budget)return;
 int cap=cnt(caps&~high),sh=cnt(req&caps);
 if(h+a+s.drops+cap-w-min(cap,sh+w-r)>budget)return;
 if(s.drops+s.nearby+cap+cnt(caps&mid&~cheap)>budget+2*min(cap,sh+w-r))return;
 U must=req;
 int id=lo(act);
 if(!must){
  dst[id]=-1; s.missing++;pieces(s,occ,0,maybe,caps,0,act^bit(id),w);s.missing--;
 }
 int slack=w-max(r,h+a-budget);
 if(slack<0)return;
 FOR(i,must?act:bit(id)){
  int t=type[i],start=orig[c][i];
  U opts=reachsq[c][i][min(w,slack+1)]&~occ;
  if(must)opts&=must&-must;
  FOR(j,opts){
    int cost=d[t][start][j];
    U nn=occ|bit(j),mm=maybe,rr=req&~bit(j);
    if((pin[t][k]&bit(j))&&!(ray[k][j]&nn))mm|=bit(j);else rr|=need[t][j]&~nn;
    if(cnt(rr)>min(w-cost,a-1))continue;
    dst[i]=j;pieces(s,nn,rr,mm,caps&~bit(j),0,act^bit(i),w-cost);
  }
 }
}
// Every possible king destination, for each of the three castling histories.
void kings(U p,int miss,int wp,int drops,int nearby){
 stats[0]++;
 U top=(p<<8)&~p;
 if(miss>budget||drops+nearby>budget)return;
 int r=moves-wp;
 for(int c=0;c<=2;c++){
  if(c>0&&r<1)continue;
  int start=orig[c][4];
  for(int k=0;k<64;k++){
   int w=r-(c!=0)-d[K][start][k];
   if(w<0||(p&bit(k)))continue;
   stats[1]++;
   U occ=p|bit(k),potential=getpin(k,pg[k]&p,occ);
   U caps=(top&~(potential<<8))&~bit(k);
   U own=caps&paw(p&~getpin(k,p&pin[N][k],occ));
   if(promo<0){
   if(cnt(own)>w)continue;
   int cap=cnt(caps&~high);
   if(miss+drops+cap-w>budget)continue;
   if(drops+nearby+cap+cnt(caps&mid&~cheap)>budget+2*w)continue;
   stats[2]++;
   State s={p,c,k,miss,drops,nearby,wp};
   for(auto &a:starts[c][k][min(7,w)]){
    if(a.rest&p)continue;
    if(miss+a.nact-min(a.nact,w)>=budget)continue;
    U req=(a.req&~p)|own;
    int q=cnt(req);
    if(q>min(a.nact,w))continue;
    int sh=cnt(req&caps);
    if(miss+a.nact+drops+cap-w-min(cap,sh+w-q)>budget)continue;
    if(drops+nearby+cap+cnt(caps&mid&~cheap)>budget+2*min(cap,sh+w-q))continue;
    stats[3]++;
    dst[4]=k; FOR(i,239^a.act)dst[i]=orig[c][i];
    pieces(s,p|a.rest,req,a.extra,caps,0,a.act,w);
   }
   }else{
    if(cnt(own&~high)>w)continue;
    int cap=cnt(caps&~high);
    if(miss+drops+cap-w>budget)continue;
    if(drops+nearby+cap+cnt(caps&mid&~cheap)>budget+2*w)continue;
    State s={p,c,k,miss,drops,nearby,wp};
    for(auto &a:starts[c][k][min(7,w)]){
     if(a.rest&p)continue;
     if(miss+a.nact-min(a.nact,w)>=budget)continue;
     U req=(a.req&~p)|own;
     int q=cnt(req);
     if(q>min(a.nact,w)+1)continue;
     if(miss+a.nact+drops+cap-w-min(cap,cnt(req&caps)+w-q)>budget)continue;
     dst[4]=k;FOR(i,239^a.act)dst[i]=orig[c][i];
     U startocc=p|a.rest;
     U possible=~startocc;
     // An arrival on a lower rank needs an additional move after promotion.
     if(q>w||!w)possible&=0xff00000000000000ULL;
     if(q>min(a.nact,w))possible&=req;
     FOR(j,possible){
      int extra=(j<56);
      if(extra>w)continue;
      U nn=startocc|bit(j);
      for(int t:{N,R,B}){
       U rr=req&~bit(j);
       if(!((pin[t][k]&bit(j))&&!(ray[k][j]&nn)))rr|=need[t][j]&~nn;
       if(cnt(rr)>min(a.nact,w-extra))continue;
       pt=t;ps=j;
       pieces(s,nn,rr,a.extra,caps&~bit(j),0,a.act,w-extra);
      }
     }
    }
   }
  }
 }
}
int indexx=0;
bool supplement;
// One branch per missing pawn, promoted survivor or surviving pawn square.
// The promotion branch costs at least five moves, so there is at most one.
void pawnset(int f,U p,int miss,int wp,int drops,int nearby){
 if(wp>pcmax||drops+nearby>budget||miss>budget)return;
 if(f==8){
  if(wp>=pcmin){
    indexx++;
    int total=0;for(int i=8;i<16;i++)if(dst[i]>=0)total+=saved[i-8][dst[i]];
    if(!supplement || total!=drops+nearby)kings(p,miss,wp,drops,nearby);
  }
  return;
 }
 dst[8+f]=-1;pawnset(f+1,p,miss+1,wp,drops,nearby);
 if(promo<0&&wp+5<=pcmax){promo=f+8;pawnset(f+1,p,miss,wp+5,drops,nearby);promo=-1;}
 for(int r=1;r<=min(6,wp>=pcmax?1:2+pcmax-wp);r++)for(int j=max(0,f-r+1);j<=min(7,f+r-1);j++){
  int dx=abs(j-f),t=r-1-(r>=3&&dx<=r-3);
  U b=bit(r*8+j);if(p&b)continue;
  int dd=max(0,dx-max(0,r-5));
  int nn=dropcost[f][r*8+j]-dd;
  dst[8+f]=r*8+j;pawnset(f+1,p|b,miss,wp+t,drops+dd,nearby+nn);
 }
}
int main(int argc,char **argv) {
 if (argc!=3) return 2;
 pcmin=pcmax=atoi(argv[1]);
 supplement=atoi(argv[2]);
 init();
 makecost();
 memcpy(saved,dropcost,sizeof saved);
 if(supplement){
    // The short-castling rook may reach f3/f4 in one more move.
    // Give it free passage to f8 if the king is charged for castling.
    allowF=true;
    makecost();
 }
 print=true;
 pawnset(0,0,0,0,0,0);
 return !cout;
}
