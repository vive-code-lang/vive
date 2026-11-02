/* Exercise FFplay's actual private CLI handlers with their native global storage. */
#include "config.h"
#include <fenv.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
int ffplay_option_program(int,char **);
#define main ffplay_option_program
#include CLI_FFPLAY_SOURCE
#undef main
#ifdef CLI_COST
#include <valgrind/callgrind.h>
#endif

static const char *held(const char *s){return s?s:"(null)";}
static void clear_options(void)
{
    av_freep(&input_filename);av_freep(&audio_codec_name);av_freep(&subtitle_codec_name);
    av_freep(&video_codec_name);file_iformat=NULL;
}
static void show(const char *label,int rc)
{
    int flags=fetestexcept(FE_ALL_EXCEPT);
    printf("row %s %d %d |%s|%s|%s|%s|%s\n",label,rc,flags,held(input_filename),
           held(audio_codec_name),held(subtitle_codec_name),held(video_codec_name),
           file_iformat?file_iformat->name:"(null)");
}
static void order(void)
{
    char input[]="relative.mov",codec[]="first",sub[]="sub-name",video[]="video-name";
    show("first-input",opt_input_file(NULL,input));input[0]='X';show("retained-filename",0);
    show("second-input",opt_input_file(NULL,"-"));show("duplicate-pinned-input",0);
    show("audio",opt_codec(NULL,"codec:a",codec));codec[0]='Z';show("held-audio",0);
    show("subtitle",opt_codec(NULL,"codec:sibling",sub));sub[0]='Q';show("held-subtitle",0);
    show("video",opt_codec(NULL,"codec:v:99",video));video[0]='P';show("held-video",0);
    show("unknown-keeps-all",opt_codec(NULL,"codec:t","reject"));
    show("missing-keeps-all",opt_codec(NULL,"codec","reject"));
    show("replace-audio",opt_codec(NULL,"codec:a:4","second"));
    show("possibly-refused-audio",opt_codec(NULL,"codec:a:4","refused"));
    show("recover-audio",opt_codec(NULL,"codec:a","recovered"));
    show("forced-format",opt_format(NULL,"f","matroska"));
    show("bad-format-clears-prior",opt_format(NULL,"f","ffplay-format-absent"));
    show("format-alias",opt_format(NULL,"f","webm"));
    clear_options();show("after-native-release",0);
    show("descriptor",opt_input_file(NULL,"-"));show("repeated-descriptor",opt_input_file(NULL,"-"));
    clear_options();show("double-dash-literal",opt_input_file(NULL,"--"));clear_options();
    show("empty-literal",opt_input_file(NULL,""));clear_options();
}
static void byte_selectors(void)
{
    for(unsigned c=1;c<256;c++){
        char name[]="codec:?:ignored";name[6]=(char)c;int rc=opt_codec(NULL,name,"decoder");
        printf("selector %u %d %d %d %d\n",c,rc,audio_codec_name!=NULL,
               subtitle_codec_name!=NULL,video_codec_name!=NULL);clear_options();
    }
    const char *names[]={"",":","codec:","nodivider",":a",":v","first:s:2","first::v",":AV",NULL};
    for(int k=0;names[k];k++){int rc=opt_codec(NULL,names[k],"value");show(names[k],rc);clear_options();}
    char very_long[4104];memset(very_long,'z',sizeof(very_long));very_long[4096]=':';
    very_long[4097]='v';very_long[4098]=0;show("long-before",opt_codec(NULL,very_long,"long"));clear_options();
    very_long[0]=':';very_long[1]='a';show("long-after",opt_codec(NULL,very_long,"long"));clear_options();
}
#if CONFIG_LIBVIVE_FFPLAY_CLI_OPTIONS
static void guarded(void)
{
    size_t page=(size_t)sysconf(_SC_PAGESIZE);
    uint8_t *a=mmap(NULL,2*page,PROT_READ|PROT_WRITE,MAP_ANONYMOUS|MAP_PRIVATE,-1,0);
    if(a==MAP_FAILED||mprotect(a+page,page,PROT_NONE))abort();
    unsigned cases=0;
    for(size_t n=0;n<65;n++){
        uint8_t *p=a+page-n;
        for(size_t pos=0;pos<=n;pos++){
            memset(p,'x',n);if(pos<n)p[pos]=':';if(pos+1<n)p[pos+1]=(pos%2?'a':'v');
            uint64_t slot,suffix,fd;
            if(!vive_play_cli_media(p,n,&slot,&suffix)||!vive_play_cli_stdin(p,n,&fd))abort();
            uint64_t expected=pos==n?0:pos+1==n?4:pos%2?1:3;
            if(slot!=expected||suffix!=(pos==n?n:pos+1)||fd)abort();
            cases++;
        }
    }
    a[page-1]='-';uint64_t fd;if(!vive_play_cli_stdin(a+page-1,1,&fd)||fd!=1)abort();
    if(munmap(a,page*2))abort();printf("bounded %u\n",cases+1);
}
#endif
int main(int argc,char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
#ifdef CLI_COST
    if(argc==4&&!strcmp(argv[1],"cost")){
        int n=atoi(argv[3]);unsigned units=0;const char *mode=argv[2];
        char valid_suffix[4100];memset(valid_suffix,'x',sizeof(valid_suffix));memcpy(valid_suffix,"codec:v",7);valid_suffix[4099]=0;
        char long_name[4100];memset(long_name,'x',sizeof(long_name));long_name[4096]=':';long_name[4097]='a';long_name[4098]='\0';
        CALLGRIND_START_INSTRUMENTATION;
        for(int i=0;i<n;i++){
            if(!strcmp(mode,"codec")){if(opt_codec(NULL,"codec:v:0","ffv1"))abort();units+=video_codec_name!=NULL;}
            else if(!strcmp(mode,"valid-long")){if(opt_codec(NULL,valid_suffix,"ffv1"))abort();units+=video_codec_name!=NULL;}
            else if(!strcmp(mode,"long")){if(opt_codec(NULL,long_name,"pcm_s16le"))abort();units+=audio_codec_name!=NULL;}
            else if(!strcmp(mode,"input")){if(opt_input_file(NULL,"-"))abort();units+=input_filename[0]=='f';av_freep(&input_filename);}
            else {if(opt_format(NULL,"f","matroska"))abort();units+=file_iformat!=NULL;}
        }
        CALLGRIND_DUMP_STATS;CALLGRIND_STOP_INSTRUMENTATION;printf("cost %s %d %u\n",mode,n,units);clear_options();return 0;
    }
#endif
    if(argc==2&&!strcmp(argv[1],"ownership"))order();
    else if(argc==2&&!strcmp(argv[1],"selectors"))byte_selectors();
#if CONFIG_LIBVIVE_FFPLAY_CLI_OPTIONS
    else if(argc==2&&!strcmp(argv[1],"guard"))guarded();
#endif
    else return 2;
    return 0;
}
