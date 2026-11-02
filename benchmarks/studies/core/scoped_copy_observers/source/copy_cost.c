#include <valgrind/callgrind.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
typedef bool Two(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
typedef bool One(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
extern Two vive_copy_separate;
extern One vive_copy_shared;
enum scenario { DISJOINT, IDENTICAL, FORWARD, BACKWARD, SHORT_INPUT, SHORT_OUTPUT };
static const char *const names[] = {"disjoint","identical","forward","backward","short-input","short-output"};
static bool shared(enum scenario k) { return k==IDENTICAL || k==FORWARD || k==BACKWARD; }
static uint8_t a[1040], b[1040], model[1040];
static void check_one(enum scenario k, size_t n, size_t reps) {
    uint64_t r=(k==BACKWARD), w=(k==FORWARD), outs[4]={0}, ref[4]={0};
    size_t ns=n+(k==BACKWARD)-(k==SHORT_INPUT), nd=n+(k==FORWARD)-(k==SHORT_OUTPUT);
    if (shared(k)) { nd=n+1; ns=nd; }
    for(size_t i=0;i<sizeof a;i++) {a[i]=(i*13+41)%251;b[i]=(i*19+7)%249;}
    memcpy(model,b,sizeof b); const uint8_t *source=shared(k)?model:a;
    for(size_t rep=0;rep<reps;rep++) {
        uint64_t i=r,j=w,byte=77,phase=0;
        while(i<r+n) {
            if(i>=ns) {phase=2;break;} byte=source[i];
            if(j>=nd) {phase=3;break;} model[j]=byte;i++;j++;
            if(j>=w+n) {phase=1;break;}
        }
        ref[0]=i;ref[1]=j;ref[2]=byte;ref[3]=phase;
    }
    char label[64]; snprintf(label,sizeof label,"%s-%zu-%zu",names[k],n,reps);
    CALLGRIND_START_INSTRUMENTATION; CALLGRIND_ZERO_STATS;
    for(size_t rep=0;rep<reps;rep++) {
        bool ok=shared(k)?vive_copy_shared(b,nd,r,w,r+n,w+n,77,0,&outs[0],&outs[1],&outs[2],&outs[3])
                         :vive_copy_separate(a,ns,b,nd,r,w,r+n,w+n,77,0,&outs[0],&outs[1],&outs[2],&outs[3]);
        if(!ok) __builtin_trap();
    }
    CALLGRIND_DUMP_STATS_AT(label); CALLGRIND_STOP_INSTRUMENTATION;
    if(memcmp(outs,ref,sizeof outs) || memcmp(b,model,sizeof b)) {fprintf(stderr,"mismatch %s\n",label);__builtin_trap();}
}
int main(void) {
    const size_t lengths[]={1,2,4,8,16,32,64,128,1024};
    for(unsigned k=0;k<6;k++) for(size_t i=0;i<sizeof lengths/sizeof *lengths;i++) check_one(k,lengths[i],256);
    puts("54 complete frame and exit checks passed");
}
