#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <valgrind/callgrind.h>
#include "values.h"

extern uintptr_t first_endpoint(const vv_slice *);
extern uintptr_t last_endpoint(const vv_slice *);
extern uintptr_t empty_endpoint(const vv_slice *);
typedef uintptr_t endpoint_fn(const vv_slice *);
int main(int argc,char **argv) {
    assert(argc==3);
    int op=atoi(argv[1]), kind=atoi(argv[2]);
    enum { N=64, REPS=64 };
    vv_owner owners[N]; uint64_t payload[N][2]; vv_slice views[N];
    for (unsigned i=0;i<N;++i) {
        payload[i][0]=i*33+7; payload[i][1]=payload[i][0]^90;
        owners[i]=(vv_owner){payload[i],2};
    }
    unsigned seen=0;
    for (unsigned begin=0;begin<=N;++begin) for (unsigned n=0;n<=N-begin;++n) {
        vv_slice v;
        assert(vv_slice_open(&v,owners,N,begin,n,sizeof *owners));
        if (!v.data) v.data=owners+begin;
        uintptr_t first=first_endpoint(&v),last=last_endpoint(&v);
        assert(first==(n?(uintptr_t)(owners+begin):0));
        assert(last==(n?(uintptr_t)(owners+begin+n-1):0));
        assert(empty_endpoint(&v)==(n==0));
        if (n) {
            assert(((const vv_owner*)first)->data==payload[begin]);
            assert(((const vv_owner*)last)->data==payload[begin+n-1]);
        }
        ++seen;
    }
    for (unsigned i=0;i<N;++i) {
        unsigned start=i/2;
        unsigned n=kind==0?0:kind==1?1:kind==2?(i%2)*(1+i%11):(i*13)%(N-start+1);
        assert(vv_slice_open(&views[i],owners,N,start,n,sizeof *owners));
        if (!views[i].data) views[i].data=owners+start;
    }
    endpoint_fn *query=op==0?first_endpoint:op==1?last_endpoint:empty_endpoint;
    uint64_t sum=0;
    CALLGRIND_START_INSTRUMENTATION;
    CALLGRIND_ZERO_STATS;
    for (unsigned k=0;k<REPS;++k) for (unsigned i=0;i<N;++i) {
        uintptr_t result=query(&views[i]);
        uint64_t val=op==2?result:(result?((const vv_owner*)result)->data[0]:0);
        sum=sum*33+val;
    }
    CALLGRIND_STOP_INSTRUMENTATION;
    printf("%u %u %" PRIu64 "\n",seen,N*REPS,sum);
}
