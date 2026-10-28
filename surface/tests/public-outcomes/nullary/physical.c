#define main observed_main
#include "observer.c"
#undef main
static uint64_t signal_first, probe_input[2], report_input[4], signal_last;
extern bool vive_public(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,
                        uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,
                        uint64_t*,uint64_t*,uint64_t*,uint64_t*);
bool vive_nested(uint64_t flow, uint64_t value,
                 uint64_t *tag,uint64_t *a,uint64_t *b,uint64_t *c) {
    return vive_public(signal_first,probe_input[0],probe_input[1],flow,value,
                       report_input[0],report_input[1],report_input[2],report_input[3],
                       signal_last,tag,a,b,c);
}
int main(int argc,char **argv) {
    if (argc != 23) return 2;
    for (unsigned i=0; i<2; ++i) probe_input[i]=number(argv[15+i]);
    for (unsigned i=0; i<4; ++i) report_input[i]=number(argv[17+i]);
    signal_first=number(argv[21]);
    signal_last=number(argv[22]);
    return observed_main(15,argv);
}
