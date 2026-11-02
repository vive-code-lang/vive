#define _GNU_SOURCE
int ffplay_original_main(int argc,char **argv);
#define main ffplay_original_main
#include SOURCE
#undef main
#include <valgrind/callgrind.h>
static int releasing;
void __real_av_freep(void *);
void __wrap_av_freep(void *);
void __wrap_av_freep(void *p)
{
    __real_av_freep(p);
    if(releasing && p==&vfilters_list){
        CALLGRIND_STOP_INSTRUMENTATION;
        CALLGRIND_DUMP_STATS;
        printf("released %d %d\n",nb_vfilters,vfilters_list!=NULL);
    }
}
int main(int argc,char **argv)
{
    const OptionDef *d=options;while(d->name&&strcmp(d->name,"vf"))d++;
    if(!d->name||argc!=2)return 84;
    int ret=d->u.func_arg(NULL,"vf","null");if(ret<0)return 85;
    if(!strcmp(argv[1],"append")) { CALLGRIND_ZERO_STATS; CALLGRIND_START_INSTRUMENTATION; }
    for(int i=0;i<256;i++)if(d->u.func_arg(NULL,"vf",i&1?"hflip":"vflip")<0)return 86;
    if(!strcmp(argv[1],"append")) { CALLGRIND_STOP_INSTRUMENTATION; CALLGRIND_DUMP_STATS; }
    for (int i=0;i<257;++i) {
        const char *expected=i==0?"null":((i-1)&1)?"hflip":"vflip";
        if (strcmp(vfilters_list[i],expected)) return 90;
        printf("item %d %s\n",i,vfilters_list[i]);
    }
    printf("append %d [%s] [%s]\n",nb_vfilters,vfilters_list[1],vfilters_list[256]);
    if(!strcmp(argv[1],"release")){releasing=1;CALLGRIND_ZERO_STATS;CALLGRIND_START_INSTRUMENTATION;}
    do_exit(NULL);
    return 0;
}
