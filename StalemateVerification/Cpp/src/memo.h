// A direct-mapped table whose lookup requires full equality. An occupied
// slot can be forgotten at any time. The generation changes for each root.
// Depth is encoded by remaining plies. Thus a live ancestor cannot match,
// and a repeated state was already exhausted unless the search has stopped.
struct alignas(64) Entry {
 int8_t pos[32];
 uint8_t moved[16];
 uint64_t pawnTypes, flags;
};
static_assert(sizeof(Entry)==64);
#ifndef MEMBITS
#define MEMBITS 15
#endif
static Entry seen[1<<MEMBITS];
static uint32_t generation;
static void resetCache(){
 if(++generation==0){memset(seen,0,sizeof(seen));generation=1;}
}
static bool visited(const Board &b,int c,int w,int a,bool pending,int doomed,int slack,const int *victim){
 if(unsigned(slack)>255||unsigned(doomed)>15)return false;
 Entry key;
 memcpy(key.pos,b.pos,32);
 for(int i=0;i<16;++i)key.moved[i]=b.pos[i]<0?0:victim[i];
 uint64_t p1,p2;
 memcpy(&p1,b.type+8,8);memcpy(&p2,b.type+24,8);
 key.pawnTypes=p1|(p2<<4);
 key.flags=uint64_t(generation)<<32|uint64_t(slack)<<24|uint64_t(doomed)<<20|
           uint64_t(w)<<16|uint64_t(a)<<12|uint64_t(c)<<11|uint64_t(pending)<<10|
           uint64_t(b.rights)<<6|uint64_t(b.ep<0?0:b.ep);
 uint64_t words[4];memcpy(words,b.pos,32);
 unsigned hash=_mm_crc32_u64(_mm_crc32_u64(_mm_crc32_u64(_mm_crc32_u64(0,words[0]),words[1]),words[2]),words[3]);
 Entry &at=seen[hash&((1<<MEMBITS)-1)];
 if(!memcmp(&key,&at,sizeof(key)))return true;
 at=key;return false;
}
