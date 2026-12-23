#include <immintrin.h>
#include <bits/stdc++.h>
#include "mob/cover.h"
#include "deaths.h"
using namespace std;
namespace E {
using U = unsigned long long;
inline int pop(U m){return __builtin_popcountll(m);}
inline int lsb(U m){return __builtin_ctzll(m);}
inline U sq(int i){return 1ULL << i;}
#define EACH(i,m) for(U i##_mask=(m), i=0;i##_mask && ((i=lsb(i##_mask)),1); i##_mask &= i##_mask-1)
enum {R,N,B,Q,K,P};
int tp[]={R,N,B,Q,K,B,N,R};
int row(int i){return i>>3;} int col(int i){return i&7;}
int dx(int a,int b){return abs(col(a)-col(b));} int dy(int a,int b){return abs(row(a)-row(b));}
U go[2][6][64],take[2][64],between[64][64],beyond[64][64];
int dist[6][64][64];
void init(){
 for(int t=0;t<6;++t){
  for(int a=0;a<64;++a)for(int b=0;b<64;++b)if(a!=b){
   int x=dx(a,b),y=dy(a,b),l=max(x,y);
   bool orth=x*y==0,dg=x==y;
   bool can=t==R?orth:t==B?dg:t==Q?(orth||dg):t==K?l==1:t==N?x*y==2:false;
   if(can)go[0][t][a]|=sq(b),go[1][t][a]|=sq(b);
   if(t==P){
    for(int c=0;c<=1;++c){
     int d=c?-1:1;
     if(x==1&&b-a>=d*8-1&&b-a<=d*8+1)take[c][a]|=sq(b);
     if((b-a==d*8)||(row(a)==(c?6:1)&&b-a==d*16))go[c][P][a]|=sq(b);
    }
    can=(go[0][P][a]|take[0][a])&sq(b);
   }
   dist[t][a][b]=can?1:99;
   if(t==R&&(orth||dg)){
    int step=(b-a)/l;
    for(int i=a+step;i!=b;i+=step)between[a][b]|=sq(i);
    for(int i=b+step;i>=0&&i<64&&dx(i,i-step)<=1;i+=step)beyond[a][b]|=sq(i);
   }
  }
  for(int k=0;k<64;++k)for(int a=0;a<64;++a)for(int b=0;b<64;++b)
    dist[t][a][b]=min(dist[t][a][b], dist[t][a][k]+dist[t][k][b]);
 }
}
struct Move{int id,to,cap,pr,castle;};
struct Board{
 U occ[2],bytype[2][6]; int8_t pos[32],who[64],type[32],ep;unsigned rights;
 inline void put(int id,int s){
   int c=id>>4,t=type[id];pos[id]=s;who[s]=id;
   occ[c]|=sq(s);bytype[c][t]|=sq(s);
 }
 inline void drop(int id){
   int c=id>>4,t=type[id],s=pos[id];pos[id]=-1;who[s]=-1;
   occ[c]^=sq(s);bytype[c][t]^=sq(s);
 }
 Board(){
   memset(this,0,sizeof(*this));memset(who,-1,sizeof(who));rights=15;ep=-1;
   for(int id=0;id<32;++id){int j=id%16;type[id]=j>=8?P:tp[j];put(id,j^(id>=16?56:0));}
 }
 inline void make(const Move&m){
  int id=m.id,c=id>>4,from=pos[id],to=m.to;
  ep=type[id]==P&&abs(to-from)==16?(from+to)/2:-1;
  auto rem=[&](int i){if(i>=0){int x=i%16;if(x==0||x==7||x==4)rights &= ~((x==0?1:x==7?2:3)<<(2*(i>>4)));}};
  rem(id);rem(m.cap);if(m.cap>=0)drop(m.cap);
  drop(id);if(m.pr>=0)type[id]=m.pr;put(id,to);
  if(m.castle>=0){drop(m.castle);put(m.castle,to+(col(to)==2?1:-1));}
 }
 inline bool attacked(int s,int c) const {
   if((take[c^1][s]&bytype[c][P])||(go[0][N][s]&bytype[c][N])||(go[0][K][s]&bytype[c][K]))return true;
   U occs=occ[0]|occ[1];
   U rays=(go[0][R][s]&(bytype[c][R]|bytype[c][Q]))|(go[0][B][s]&(bytype[c][B]|bytype[c][Q]));
   EACH(a,rays)if(!(between[a][s]&occs))return true;
   return false;
 }
 inline bool check(int c)const{return attacked(pos[c*16+4],1-c);}
 template<class F> bool gen(int c,F fn,U src=~0ULL,U dst=~0ULL)const {
   U all=occ[0]|occ[1],allowed=dst&~occ[c]&~bytype[1-c][K];
   EACH(a,occ[c]&src){
    int id=who[a],t=type[id];
    U cand=t==P?(go[c][P][a]&~all)|(take[c][a]&(occ[1-c]|(ep<0?0:sq(ep)))):go[c][t][a];
    EACH(b,cand&allowed){
     if(between[a][b]&all)continue;
     int cap=who[b]; if(t==P&&int(b)==ep)cap=who[b^8];
     if(t==P&&(row(b)==0||row(b)==7)){for(int r:{Q,R,B,N})if(fn(Move{id,int(b),cap,r,-1}))return true;}
     else if(fn(Move{id,int(b),cap,-1,-1}))return true;
    }
   }
   if((rights&(3<<(2*c))) && (src&bytype[c][K])){
    for(int j=0;j<2;++j)if(rights&(1<<(j+2*c))){
      int king=4+16*c, rook=7*j+16*c, from=pos[king], to=from+(j?2:-2);
      if((dst&sq(to))&&!(between[from][pos[rook]]&all)&&!check(c)&&!attacked((from+to)/2,1-c)&&fn(Move{king,to,-1,-1,rook}))return true;
    }
   }
   return false;
 }
 bool canmove(int c)const{
   return gen(c,[&](Move m){Board b=*this;b.make(m);return !b.check(c);});
 }
};
string name(int x){return x<0?"--":string(1,'a'+col(x))+char('1'+row(x));}
#include "potential.h"
#include "memo.h"
struct Solver{
 bool useMemo=false;
 Potential pot;int spareAll;int victim[16]={};
 int target[16],kind[16],castle,extra=99;int price[16][64];U block,home,missing;int nreq; struct Req{U opt;int kind;};Req groups[16];
 long long nodes=0,limit=0,hist[32]={};
 pair<int,int> moves[40];string answer;
 bool aborted=false;
 void setup(const int *tar,int cm=0,U pins=0,U bl=0){castle=cm;
  for(int i=0;i<16;i++){
   int x=tar[i];
   target[i]=x<0?-1:(x&63);
   kind[i]=(x>=64)?(x/64-1):(i>=8?P:tp[i]);
   int z=target[i];
   for(int j=0;j<64;j++)
    if(x<0)price[i][j]=0;
    else if(x<64)price[i][j]=dist[kind[i]][j][z];
    else {
      int d=99;
      for(int a=56;a<64;a++)d=min(d,dist[P][j][a]+dist[kind[i]][a][z]);
      price[i][j]=d;
    }
  }
  block=home=missing=0;nreq=0;
  for(int i=0;i<16;i++)if(target[i]<0)missing|=sq(i);else home|=sq(target[i]);
  int k=target[4]; if(bl||pins){block=bl;}else
  for(int i=8;i<16;i++)if(target[i]>=0&&kind[i]==P){
   int p=target[i];if(home&sq(p+8))continue;
   if(col(k)!=col(p)&&(beyond[k][p]&~home)&&!(between[k][p]&home)&&!(sq(p+(p-k)/max(dx(k,p),dy(k,p)))&home))continue;
   block|=sq(p+8);
  }
  EACH(i,block)groups[nreq++]={sq(i),-1};
  EACH(i,pins){
    U ray=beyond[k][i];
    EACH(q,ray&home)ray&=~(sq(q)|beyond[k][q]);
    if(ray&block)continue;
    groups[nreq++]={ray,col(k)==col(i)||row(k)==row(i)?R:B};
  }
 }
 int cost(const Board&b,int i,int a)const{
   int z=target[i];if(z<0)return 0;if(a<0)return 99;
   if(i>=8&&b.type[i]!=P)return b.type[i]==kind[i]?dist[kind[i]][a][z]:99;
   return price[i][a];
 }
 int need(const Board&b,bool pending)const{
  int d=pending;
  if(pending&&!(b.rights&(castle==1?2:1)))return 99;
  for(int i=0;i<16;++i){
    int from=b.pos[i];
    if(pending){
      if(i==4)from=castle==1?6:2;
      else if(i==(castle==1?7:0))from=castle==1?5:3;
      else if(from>=0&&(sq(from)&(castle==1?0x60ULL:0xeULL))&&from==target[i])d+=2;
    }
    d+=cost(b,i,from);
  }
  return d;
 }
 bool solve(const Board&b,int c,int w,int a,int dep,bool pending,int doomed,int slack){
  if(slack<0)return false;
  if(limit&&nodes>=limit){aborted=true;return true;}
  ++nodes;++hist[dep];
  int d=need(b,pending),ex=w-d;
  if(ex<0||doomed<0)return false;
  int sp=min(ex,doomed);
  int captures=pop(b.occ[0])-pop(home);
  if(captures>a)return false;
  if(c==0&&captures==0&&d==0&&!b.check(0)&&!b.canmove(0)){
   answer="";for(int j=0;j<dep;++j)answer+=name(moves[j].first)+name(moves[j].second)+" ";return true;
  }
  if((!c&&w==0)||(c&&a==0))return false;

  U src=~0ULL,dst=~0ULL;
  U req=block&~b.occ[1];
  if(b.rights&12)req&=~(sq(59)|sq(61));
  if(pop(req)>a)return false;
  int free=a-captures;
  U needsmove=0;
  U groupdest=0;
  int ngr=0,nextra=0;
  U victims=0;
  EACH(i,missing)if(b.pos[i]>=0)victims|=sq(b.pos[i]);
  if(pending)victims|=sq(castle==1?5:3);
  if(b.ep>=0&&c)victims|=sq(b.ep);
  for(int j=0;j<nreq;j++){
    auto g=groups[j];
    U standing=g.kind<0?b.occ[1]:(b.bytype[1][g.kind]|b.bytype[1][Q]);
    if((b.rights&12)&&g.kind!=B)standing|=sq(59)|sq(61);
    if(g.opt&standing)continue;
    ++ngr;groupdest|=g.opt;
    if(!(g.opt&victims))++nextra;
  }
  if(ngr>a||nextra>sp+free)return false;
  if(useMemo&&dep>=4&&!c&&visited(b,c,w,a,pending,doomed,slack,victim))return false;
  if(free<=pop(req)){
   EACH(q,req){
    bool can=false;
    EACH(i,missing){
     int s=b.pos[i];if(s<0)continue;
     int t=b.type[i];
     if(dist[t][s][q]<=sp||(t==P&&sp>=7-row(s))||(t==P&&int(q)==s-8&&b.ep==int(q))||(t==P&&sp&&row(s)==1&&int(q)==s+8)||(pending&&i==(castle==1?7:0))){can=true;break;}
    }
    if(!can)needsmove|=sq(q);
   }
   if(pop(needsmove)>free)return false;
  }
  if(c){
    if(free==pop(needsmove))dst=b.occ[0]|needsmove|(b.ep<0?0:sq(b.ep));
    if(ngr==a)dst&=groupdest;
    if(nextra==sp+free)dst&=groupdest|victims;
  }else if(!ex&&!pending){
    src=0;for(int i=0;i<16;++i)if(target[i]>=0&&cost(b,i,b.pos[i])>0)src|=sq(b.pos[i]);
  }
  return b.gen(c,[&](Move m){
    if(c&&m.cap>=0&&target[m.cap]>=0)return false;
    int consume=0;
    if(!c){
      if(m.castle>=0){
        if(!pending||m.castle!=(castle==1?7:0))return false;
      }else{
        if(pending&&(m.id==4||m.id==(castle==1?7:0)))return false;
        if(m.pr>=0&&target[m.id]>=0&&m.pr!=kind[m.id])return false;
        if(target[m.id]<0){if(!sp)return false;consume=1;}
        else if((!pending||b.pos[m.id]!=target[m.id]) && cost(b,m.id,m.to)-cost(b,m.id,b.pos[m.id])+1>ex)return false;
      }
    }
    int next=slack;
    if(c){
      int pay=m.cap<0?pot.F:victim[m.cap];
      next+=pot.val[m.pr<0?b.type[m.id]:m.pr][m.to]-pot.val[b.type[m.id]][b.pos[m.id]]-pot.A-pot.D*pay;
      if(m.castle>=0)next+=pot.val[R][col(m.to)==2?59:61]-pot.val[R][b.pos[m.castle]];
    }else if(m.cap>=0&&(m.id<8||kind[m.id]!=P||target[m.id]<0)){
      next-=pot.val[b.type[m.cap]][b.pos[m.cap]];
    }
    if(next<0)return false;
    Board t=b;t.make(m);
    if(t.check(c))return false;
    moves[dep]={b.pos[m.id],m.to};
    victim[m.id&15]+=consume;
    bool res=solve(t,c^1,w-!c,a-c,dep+1,pending&&(c||m.castle<0),doomed-consume,next);
    victim[m.id&15]-=consume;
    return res;
  },src,dst);
 }
 bool run(int n){
   Board b;
   pot.build(target,kind,nreq,groups,castle,spareAll);
   int x=n/2;
   auto go=[&](int c,int y,int delta){
     int start=y*pot.A+pot.D*(pot.F*(y-pop(missing))+extra-delta)-pot.base;
     resetCache();
     return solve(b,c,x-delta,y,0,castle,extra-delta,start);
   };
   if(n==18) return go(0,9,0);
   return go(1,(n+1)/2,n%2==0)||go(0,n/2,0);
 }
};
}
#ifndef INCLUDED
int main(int argc,char**argv) {
 using namespace E;
 ios::sync_with_stdio(false);
 if(argc!=2) return 2;
 int n=atoi(argv[1]);
 if(n!=17&&n!=18&&n!=19) return 2;
 init();
 int tar[16];
 while(cin>>tar[0]){
  for(int i=1;i<16;i++) if(!(cin>>tar[i]))return 2;
  int cm,spare,base,more,used;
  U pins,bl;
  if(!(cin>>cm>>spare>>pins>>bl>>base>>more>>used))return 2;
  // Every interrupted row is restarted from the initial position with
  // a full equality cache and no node limit.
  auto test=[&](bool cache){
    Solver s;
    s.setup(tar,cm,pins,bl);
    s.extra=spare-used;
    s.spareAll=spare;
    s.useMemo=cache;
    if(n==18&&!cache)s.limit=1500000;
    bool ok=s.run(n);
    // An immobile promoted queen also meets the rook constraints.
    if(!ok)for(int i=8;i<16;i++)if(tar[i]>=64&&tar[i]<128){
      tar[i]+=3*64;
      s.setup(tar,cm,pins,bl);
      ok=s.run(n);
      tar[i]-=3*64;
      break;
    }
    if(s.aborted)return false;
    if(ok)cout<<"FOUND "<<s.nodes<<" "<<s.answer<<"\n";
    else cout<<"none "<<s.nodes<<"\n";
    return true;
  };
  if(!test(false)&&!test(true))return 3;
 }
 return !cout;
}
#endif
