#define _GNU_SOURCE
#include <signal.h>
#include <sys/time.h>
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <ucontext.h>
#include <dlfcn.h>
#include <link.h>
#include <stdatomic.h>
// x86-64 Linux. Record interrupted PCs, resolve after the timer has stopped.
static _Atomic int count;
static uintptr_t pc[524288];
static void sample(int sig,siginfo_t* info,void* ctx) {
 int i=atomic_fetch_add(&count,1);
 if (i<524288)pc[i]=((ucontext_t*)ctx)->uc_mcontext.gregs[REG_RIP];
}
static uintptr_t base,top;
static int segments(struct dl_phdr_info *info,size_t size,void *p){
 base=info->dlpi_addr;
 for(int k=0;k<info->dlpi_phnum;k++) {
 const ElfW(Phdr)* s=info->dlpi_phdr+k;
 if (s->p_type==PT_LOAD && top<base+s->p_vaddr+s->p_memsz) top=base+s->p_vaddr+s->p_memsz;
 }
 return 1;
}
__attribute__((constructor)) static void begin(void){
 dl_iterate_phdr(segments,0);
 struct sigaction a={.sa_sigaction=sample,.sa_flags=SA_SIGINFO|SA_RESTART};
 sigaction(SIGPROF,&a,0);
 struct itimerval t={{0,1000},{0,1000}};
 setitimer(ITIMER_PROF,&t,0);
}
__attribute__((destructor)) static void end(void) {
 struct itimerval t={0};setitimer(ITIMER_PROF,&t,0);
 FILE* fp=fopen(getenv("SAMPLES")?getenv("SAMPLES"):"pcs","w");
 if (!fp)return;
 for(int i=0;i<count && i<524288;i++){
 Dl_info d;
 if(pc[i]>=base&&pc[i]<top)fprintf(fp,"0x%lx\n",pc[i]-base);
 else if(dladdr((void*)pc[i],&d))fprintf(fp,"%s\n",d.dli_sname?d.dli_sname:d.dli_fname);
 else fprintf(fp,"other\n");
 }
 fclose(fp);
}
