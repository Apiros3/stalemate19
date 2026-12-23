#include <lean/lean.h>
struct timespec { long tv_sec; long tv_nsec; };
extern int clock_gettime(int,struct timespec *);
#define CLOCK_PROCESS_CPUTIME_ID 2
lean_obj_res sample_time(uint8_t ok, lean_obj_arg w) {
 struct timespec ts;
 clock_gettime(CLOCK_PROCESS_CPUTIME_ID,&ts);
 return lean_io_result_mk_ok(lean_box_uint64((uint64_t)ts.tv_sec*1000000000+ts.tv_nsec));
}
