#define _GNU_SOURCE
int ffplay_original_main(int argc, char **argv);
#define main ffplay_original_main
#include SOURCE
#undef main
#include <valgrind/callgrind.h>

int main(int argc, char **argv)
{
    const OptionDef *def=options;
    while (def->name && strcmp(def->name,argv[1])) def++;
    if(!def->name || argc<3) return 90;
    av_log_set_level(AV_LOG_QUIET);
    int sum=0;
    for(int round=0;round<2;round++) {
        if(round) { CALLGRIND_ZERO_STATS; CALLGRIND_START_INSTRUMENTATION; }
        for(int j=0;j<256;j++) sum+=def->u.func_arg(NULL,argv[1],argv[2]);
        if(round) { CALLGRIND_STOP_INSTRUMENTATION; CALLGRIND_DUMP_STATS; }
    }
    printf("256 %d %d %d\n",sum,av_sync_type,(int)show_mode);
    return 0;
}
