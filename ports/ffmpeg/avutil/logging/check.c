/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/log.h"
#include "libavutil/version.h"

typedef struct LogObject { const AVClass *cls; struct LogObject *parent; int offset; const char *name; } LogObject;
static LogObject parent, child;
static int names, categories, *clear_prefix;
static const char *item(void *ptr)
{
    LogObject *o = ptr; names++;
    if (clear_prefix) *clear_prefix = 0;
    return o->name;
}
static AVClassCategory category(void *ptr)
{
    LogObject *o = ptr; categories++;
    return o == &parent ? AV_CLASS_CATEGORY_MUXER : AV_CLASS_CATEGORY_DECODER;
}
static const AVClass cls = { .class_name="base", .item_name=item, .version=LIBAVUTIL_VERSION_INT,
                             .get_category=category, .category=AV_CLASS_CATEGORY_INPUT,
                             .parent_log_context_offset=offsetof(LogObject,parent),
                             .log_level_offset_offset=offsetof(LogObject,offset) };

static int64_t clock_value = INT64_C(1700000000123456);
int64_t ff_vlog_test_time(void) { int64_t r=clock_value; clock_value += 10073; return r; }
static int format(LogObject *o, int level, char *buf, int n, int *p, const char *fmt, ...)
{
    va_list args; va_start(args,fmt); int r=av_log_format_line2(o,level,fmt,args,buf,n,p); va_end(args); return r;
}
static void print_text(const char *text)
{
    char pa[40], ca[40]; snprintf(pa,sizeof(pa),"%p",(void *)&parent); snprintf(ca,sizeof(ca),"%p",(void *)&child);
    while (*text) {
        if (!strncmp(text,pa,strlen(pa))) { fputs("<parent>",stdout); text+=strlen(pa); }
        else if (!strncmp(text,ca,strlen(ca))) { fputs("<child>",stdout); text+=strlen(ca); }
        else putchar((unsigned char)*text++);
    }
}
static void public_lines(void)
{
    static const int levels[] = { AV_LOG_QUIET,-7,-1,AV_LOG_PANIC,AV_LOG_ERROR,AV_LOG_INFO,AV_LOG_DEBUG,AV_LOG_TRACE,57,912 };
    static const int sizes[] = {0,1,2,5,9,14,21,37,60,71};
    for (int flags=0; flags<16; flags++) {
        av_log_set_flags(flags);
        for (unsigned i=0;i<sizeof(levels)/sizeof(*levels);i++) for(unsigned j=0;j<sizeof(sizes)/sizeof(*sizes);j++) {
            char line[75];memset(line,0xa5,sizeof(line));int p=1;
            int ret=format(NULL,levels[i],line+1,sizes[j],&p,"%.*s/%d%c",9,"abcdef0123456",-71,i%2?'\n':'\r');
            fwrite(&ret,sizeof(ret),1,stdout);fwrite(&p,sizeof(p),1,stdout);fwrite(line,sizeof(line),1,stdout);
        }
    }
    AVClass variant=cls; child.cls=&variant;
    for (int change=0; change<5; change++) {
        int p=1,n1=0,n2=0;char buf[512];
        parent.parent=NULL;child.parent=change==1?NULL:&parent;
        variant.item_name=change==2?NULL:item;variant.get_category=change==3?NULL:category;
        if(change==4) clear_prefix=&p;
        av_log_set_flags(AV_LOG_PRINT_LEVEL|AV_LOG_PRINT_DATETIME);
        int ret=format(&child,AV_LOG_WARNING,buf,sizeof(buf),&p,"visible%n%c%s%n", &n1,0,"\n",&n2);
        printf("%d %d %d %d ",ret-(int)strlen(buf),p,n1,n2);print_text(buf);putchar('\n');
        ret=format(&child,AV_LOG_TRACE,buf,sizeof(buf),&p,"continued\r");
        printf("%d %d ",ret-(int)strlen(buf),p);print_text(buf);putchar('\n');
        clear_prefix=NULL;
    }
    child.cls=&cls;child.parent=&parent;
    int p=1;
    assert(format(NULL,AV_LOG_INFO,NULL,0,&p,"%s","\n")>0);
    char large[70001],buf[72];memset(large,'x',sizeof(large)-2);large[sizeof(large)-2]='\n';large[sizeof(large)-1]=0;
    int ret=format(NULL,AV_LOG_INFO,buf,sizeof(buf),&p,"%s",large);printf("%d %d %d\n",ret,p,names);
}

static void terminal_lines(void)
{
    av_log_set_level(AV_LOG_TRACE);
    av_log_set_flags(AV_LOG_SKIP_REPEATED|AV_LOG_PRINT_LEVEL);
    av_log(&child,AV_LOG_WARNING,"word\1\7\10\13\16\37\177\n");
    for(int i=0;i<4;i++) av_log(&child,AV_LOG_WARNING,"same line\n");
    av_log(NULL,AV_LOG_INFO,"update\r"); av_log(NULL,AV_LOG_INFO,"update\r");
    for(int i=0;i<2;i++) av_log(NULL,AV_LOG_DEBUG|AV_LOG_C(77),"blue\n");
    av_log(NULL,AV_LOG_INFO|AV_LOG_C(41),"tinted info\n");
    av_log(NULL,AV_LOG_VERBOSE,"no newline "); av_log(&child,AV_LOG_INFO,"continuation\n");
    char longer[1301];memset(longer,'q',sizeof(longer)-2);longer[sizeof(longer)-2]='\n';longer[sizeof(longer)-1]=0;
    av_log(NULL,AV_LOG_INFO,"%s",longer);longer[1200]='Z';av_log(NULL,AV_LOG_INFO,"%s",longer);
    av_log(NULL,AV_LOG_QUIET,"%s","");
    AVClass older=cls;
    child.cls=&older;
    int revisions[]={ (51<<16)|(59<<8)|99, (51<<16)|(58<<8)|100, -1, LIBAVUTIL_VERSION_INT };
    for(unsigned i=0;i<sizeof(revisions)/sizeof(*revisions);i++) {
        older.version=revisions[i];
        if(i==3) older.category=AV_CLASS_CATEGORY_NB;
        av_log(&child,AV_LOG_WARNING,"version %d\n",revisions[i]);
    }
    child.cls=&cls;
    av_log_set_flags(AV_LOG_PRINT_DATETIME|AV_LOG_PRINT_LEVEL);
    av_log(&child,AV_LOG_INFO,"dated\n");
    av_log_set_flags(AV_LOG_PRINT_TIME);
    av_log(NULL,AV_LOG_INFO,"time\n");
    av_log_set_level(AV_LOG_ERROR);av_log(NULL,AV_LOG_WARNING,"discarded\n");
    printf("items %d, categories %d\n",names,categories);
}
int main(int argc,char **argv)
{
    parent=(LogObject){&cls,NULL,0,"parent"};child=(LogObject){&cls,&parent,0,"child"};
    if(argc==2 && !strcmp(argv[1],"--terminal")) terminal_lines();
    else public_lines();
    return ferror(stdout)||ferror(stderr);
}
