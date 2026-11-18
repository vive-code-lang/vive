/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/channel_layout.h"
#include "libavutil/dict.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct Node {
    const AVClass *class;
    struct Node *children[2];
    char *name, *tail;
    int number;
    char **list;
    unsigned list_count;
    AVDictionary *tags;
    AVChannelLayout layout;
} Node;
static const AVOptionArrayDef array = { .def = "first,second" };
#define A AV_OPT_FLAG_AUDIO_PARAM
#define V AV_OPT_FLAG_VIDEO_PARAM
#define E AV_OPT_FLAG_ENCODING_PARAM
static const AVOption options[] = {
    {"na:me",NULL,offsetof(Node,name),AV_OPT_TYPE_STRING,{.str="normal"},.flags=A},
    {"nu'm",NULL,offsetof(Node,number),AV_OPT_TYPE_INT,{.i64=2},-9,9,A|E},
    {"const",NULL,0,AV_OPT_TYPE_CONST,{.i64=4},.flags=A,.unit="unit"},
    {"a=b\\c",NULL,offsetof(Node,tail),AV_OPT_TYPE_STRING,.flags=V},
    {"list",NULL,offsetof(Node,list),AV_OPT_TYPE_STRING|AV_OPT_TYPE_FLAG_ARRAY,{.arr=&array},.flags=V|E},
    {"tags",NULL,offsetof(Node,tags),AV_OPT_TYPE_DICT,.flags=E},
    {"layout",NULL,offsetof(Node,layout),AV_OPT_TYPE_CHLAYOUT,{.str="stereo"}},
    {NULL}
};
static unsigned children_calls;
static void *child(void *object, void *previous)
{
    Node *n=object;
    children_calls++;
    if (!previous) return n->children[0];
    return previous==n->children[0] ? n->children[1] : NULL;
}
static const AVClass cls={.class_name="serialize-node",.item_name=av_default_item_name,.option=options,
                          .version=LIBAVUTIL_VERSION_INT,.child_next=child};

static int fail_growth, fail_value, fail_final;
static size_t final_size;
void *__real_av_malloc(size_t);
void *__real_av_realloc(void *,size_t);
char *__real_av_strdup(const char *);
void *__real_av_memdup(const void *,size_t);
void *__wrap_av_malloc(size_t size)
{
    return fail_final && size==final_size ? NULL : __real_av_malloc(size);
}
void *__wrap_av_realloc(void *p,size_t size)
{
    if (fail_growth && size>1024) return NULL;
    return __real_av_realloc(p,size);
}
char *__wrap_av_strdup(const char *s)
{
    if (fail_value && s && !strcmp(s,"fail-this-value")) return NULL;
    return __real_av_strdup(s);
}
void *__wrap_av_memdup(const void *s,size_t size)
{
    if (fail_final && size>7 && !memcmp(s,"na\\:me=",7)) return NULL;
    return __real_av_memdup(s,size);
}

static void init(Node *n, int id)
{
    n->class=&cls;
    av_opt_set_defaults(n);
    if (id) {
        const char *values[]={"", "root:one=two", " 'child A' ", "br\\\\anch:\xff", "tail\nnode"};
        assert(!av_opt_set(n,"na:me",values[id],0));
        assert(!av_opt_set(n,"a=b\\c",id==3?"three:four":"x=y\\z'",0));
        n->number=id;
        assert(!av_dict_set(&n->tags,"dup","one",AV_DICT_MULTIKEY));
        assert(!av_dict_set(&n->tags,"dup","two",AV_DICT_MULTIKEY));
    }
}
static void text(const char *s)
{
    if (!s) { putchar('-'); return; }
    for (const unsigned char *p=(const void*)s; *p; p++) printf("%02x",*p);
}
static void row(Node *root, int mask, int flags, int key, int pair)
{
    static char sentinel[]="previous-output";
    char *out=sentinel;
    children_calls=0;
    int ret=av_opt_serialize(root,mask,flags,&out,(char)key,(char)pair);
    printf("row %d %d %d %d %d %u ",mask,flags,key,pair,ret,children_calls);
    text(out); putchar('\n');
    if(out!=sentinel) av_free(out);
}
static int matrix(void)
{
    Node tree[4]={0};
    const int masks[]={0,A,V,E,A|E,V|E,A|V,-1};
    const unsigned char separators[][2]={{'=',':'},{';',','},{'\'', '"'},{'\t',' '},
                                          {0xe4,0xfd},{'\\',':'},{'=',0},{'=', '='}};
    for(unsigned i=0;i<4;i++)init(&tree[i],i+1);
    for(int shape=0;shape<3;shape++) {
        if(shape>=1)tree[0].children[0]=&tree[1];
        if(shape==2){tree[0].children[1]=&tree[2]; tree[1].children[0]=&tree[3];}
        for(unsigned m=0;m<sizeof(masks)/sizeof(*masks);m++)
            for(int f=0;f<8;f++)
                for(unsigned t=0;t<sizeof(separators)/sizeof(*separators);t++)
                    row(tree,masks[m],f,separators[t][0],separators[t][1]);
    }
    for(int byte=0;byte<256;byte++) {
        row(tree,0,5,byte,':'); row(tree,A,2,'=',byte);
    }
    const AVOption odd_options[]={
        {"layout",NULL,offsetof(Node,layout),AV_OPT_TYPE_CHLAYOUT,{.str="unknown-layout"}},
        {"missing",NULL,0,AV_OPT_TYPE_INT,.flags=V},{NULL}};
    const AVClass odd_class={.class_name="bad-default",.item_name=av_default_item_name,.option=odd_options,
                              .version=LIBAVUTIL_VERSION_INT};
    Node odd={.class=&odd_class};
    av_channel_layout_default(&odd.layout,2);
    printf("invalid-default %d\n",av_opt_is_set_to_default(&odd,odd_options));
    row(&odd,0,AV_OPT_SERIALIZE_SKIP_DEFAULTS|AV_OPT_SERIALIZE_OPT_FLAGS_EXACT,'=',':');
    row(&odd,V,AV_OPT_SERIALIZE_OPT_FLAGS_EXACT,'=',':');
    av_channel_layout_uninit(&odd.layout);
    row(NULL,0,0,'=',':');row(NULL,0,0,'=','=');
    printf("null-output %d\n",av_opt_serialize(tree,0,0,NULL,'=',':'));
    for(unsigned i=0;i<4;i++)av_opt_free(&tree[i]);
    return 0;
}

static int lifetime(const char *mode)
{
    Node root={0}, sub={0}, branch={0}; init(&root,1); init(&sub,2); init(&branch,3);
    root.children[0]=&sub; root.children[1]=&branch;
    char *external=NULL, **out=&external;
    int flags=AV_OPT_SERIALIZE_SEARCH_CHILDREN, getter_error=0;
    if (!strcmp(mode,"own-root")||!strcmp(mode,"fail-root")) out=&root.name;
    if (!strcmp(mode,"own-child")||!strcmp(mode,"fail-child")) out=&sub.tail;
    if (!strcmp(mode,"own-array")||!strcmp(mode,"fail-array")) out=&branch.list[1];
    if (!strcmp(mode,"fail-root")||!strcmp(mode,"fail-child")||!strcmp(mode,"fail-array")||!strcmp(mode,"fail-external")) {
        assert(!av_opt_set(&sub,"na:me","fail-this-value",0));getter_error=1;
    }
    if (!strcmp(mode,"growth")) {
        char long_value[2051]; memset(long_value,'V',sizeof(long_value)-1);long_value[sizeof(long_value)-1]=0;
        assert(!av_opt_set(&sub,"na:me",long_value,0));
    }
    char *expected=NULL;
    assert(!av_opt_serialize(&root,0,flags,&expected,'=',':'));
    char *old=(out==&external||!*out)?NULL:av_strdup(*out);
    final_size=strlen(expected)+1;
    fail_growth=!strcmp(mode,"growth"); fail_value=getter_error; fail_final=!strcmp(mode,"final");
    int rc=av_opt_serialize(&root,0,flags,out,'=',':');
    fail_growth=fail_value=fail_final=0;
    printf("edge %s rc=%d bytes=%zu complete=%d preserved=%d\n",mode,rc,*out?strlen(*out):0,
           *out&&!strcmp(*out,expected),old&&*out&&!strcmp(*out,old));fflush(stdout);
    av_free(old);av_free(expected);av_free(external);av_opt_free(&root);av_opt_free(&sub);av_opt_free(&branch);
    return 0;
}
int main(int argc,char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    return argc==1?matrix():lifetime(argv[1]);
}
