/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include <assert.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static int malloc_fail, realloc_fail, malloc_calls, realloc_calls;
static char log_text[4096];
static size_t log_size;
void *__real_av_malloc(size_t);
void *__real_av_realloc(void *, size_t);

void *__wrap_av_malloc(size_t size)
{
    return ++malloc_calls == malloc_fail ? NULL : __real_av_malloc(size);
}
void *__wrap_av_realloc(void *ptr, size_t size)
{
    return ++realloc_calls == realloc_fail ? NULL : __real_av_realloc(ptr, size);
}
static void log_option(void *ctx, int level, const char *fmt, va_list args)
{
    if (level > AV_LOG_DEBUG)
        return;
    int n = vsnprintf(log_text + log_size, sizeof(log_text) - log_size, fmt, args);
    assert(n >= 0 && (size_t)n < sizeof(log_text) - log_size);
    log_size += n;
}
static void string(const char *s)
{
    if (!s) { putchar('-'); return; }
    putchar('[');
    for (const unsigned char *p = (const unsigned char *)s; *p; p++)
        printf("%02x", *p);
    putchar(']');
}
static void fail(int m, int r)
{
    malloc_calls = realloc_calls = 0;
    malloc_fail = m;
    realloc_fail = r;
}
static void split(const char *src, const char *keys, const char *pairs, unsigned flags, int m, int r)
{
    static char oldkey[] = "old-key", oldval[] = "old-value";
    char *key = oldkey, *val = oldval;
    const char *cursor = src;
    fail(m, r);
    int status = av_opt_get_key_value(&cursor, keys, pairs, flags, &key, &val);
    printf("split %d %td %d %d ", status, cursor - src, malloc_calls, realloc_calls);
    fail(0, 0);
    string(key); putchar(' '); string(val); putchar('\n');
    if (status < 0)
        assert(cursor == src && key == oldkey && val == oldval);
    else {
        av_free(key);
        av_free(val);
    }
}
static unsigned state = 1234567;
static unsigned next(void)
{
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
}
static void split_cases(void)
{
    static const char *const terms[][2] = {{"=", ":"}, {"@=", "+:"}, {"/", "."}, {"", "@:"},
        {"#", ""}, {" ", ": "}, {"=\xff", "\xfe:"}, {"'\\", "'\\"}};
    static const char *const example[] = {"", " ", "=", "=v", "  @ value", "a", "a=", "a=   ",
        "a\tb=c", "name/key . = value ", "UP.1/-_=abc:def", "99@A+B", "x@:",
        "a='b:c':d", "a=escaped\\:colon:tail", " a\v=b", " a\f=b", "a=foo\\",
        "a=foo 'quoted  '   :", "'a=b'=x", "a=\\'", "a=::", "\xff=v", "k=\xff\xfe:tail"};
    for (unsigned i = 0; i < sizeof(example)/sizeof(*example); i++)
        for (unsigned t = 0; t < sizeof(terms)/sizeof(*terms); t++)
            for (unsigned flags = 0; flags < 4; flags++)
                split(example[i], terms[t][0], terms[t][1], flags, 0, 0);
    for (unsigned byte = 1; byte <= 255; byte++) {
        char tests[][12] = {{(char)byte,'=','v',0}, {'a',(char)byte,'=', 'v',0}, {'a','=',(char)byte,':','z',0}};
        for (unsigned j = 0; j < 3; j++)
            for (unsigned implicit = 0; implicit < 2; implicit++)
                split(tests[j], "=", ":|", implicit, 0, 0);
    }
    static const char alphabet[] = "ab9_-./ \t\v\r\n\f=:\\'\xff@|";
    for (unsigned i = 0; i < 4096; i++) {
        char text[35];
        unsigned n=next()%sizeof(text);
        for (unsigned j=0; j<n; j++) text[j]=alphabet[next()%(sizeof(alphabet)-1)];
        text[n] = 0;
        unsigned t = next()%(sizeof(terms)/sizeof(*terms));
        split(text, terms[t][0], terms[t][1], next()&3, 0, 0);
    }
    for (unsigned i=0; i<sizeof(example)/sizeof(*example); i++)
        for (unsigned flag=0; flag<2; flag++)
            for (unsigned m=0; m<=1; m++)
                for (unsigned r=0; r<=2; r++)
                    split(example[i], "=", ":", flag, m, r);
}

typedef struct Child { const AVClass *class; char *nested; } Child;
typedef struct Config { const AVClass *class; Child child; char *text, *other; int level; AVDictionary *tags; } Config;
static const AVOption child_options[]={{"nested",NULL,offsetof(Child,nested),AV_OPT_TYPE_STRING},{NULL}};
static const AVClass child_cls={.class_name="child",.item_name=av_default_item_name,.option=child_options,.version=LIBAVUTIL_VERSION_INT};
static void *child_next(void *obj, void *prev) { return prev ? NULL : &((Config*)obj)->child; }
static const AVOption opts[]={
    {"text",NULL,offsetof(Config,text),AV_OPT_TYPE_STRING}, {"other",NULL,offsetof(Config,other),AV_OPT_TYPE_STRING},
    {"level",NULL,offsetof(Config,level),AV_OPT_TYPE_INT,{.i64=1},-5,10},
    {"tags",NULL,offsetof(Config,tags),AV_OPT_TYPE_DICT},{NULL}};
static const AVClass cls={.class_name="option-object",.item_name=av_default_item_name,.option=opts,.child_next=child_next,.version=LIBAVUTIL_VERSION_INT};
static void apply(const char *src, const char *keys, const char *pairs, const char *const *shorts,
                  int legacy, int m, int r)
{
    Config c={.class=&cls,.child.class=&child_cls};
    av_opt_set_defaults(&c); av_opt_set_defaults(&c.child);
    log_size=0; log_text[0]=0;
    fail(m,r);
    int ret=legacy ? av_set_options_string(&c,src,keys,pairs) : av_opt_set_from_string(&c,src,shorts,keys,pairs);
    /* A typed setter may allocate internally, for example when evaluating
     * a number. Compare its public outcome at each injected failure. */
    printf("set %d %d %d ",legacy,ret,c.level);
    fail(0,0);
    string(c.text); putchar(' '); string(c.other); putchar(' '); string(c.child.nested);
    const AVDictionaryEntry *e=NULL;
    while ((e=av_dict_iterate(c.tags,e))) { putchar(' '); string(e->key); string(e->value); }
    putchar(' '); string(log_text); putchar('\n');
    av_opt_free(&c); av_opt_free(&c.child);
}
static void set_cases(void)
{
    const char *const a[]={"text","other","level",NULL},*const b[]={"other",NULL},*const empty[]={NULL};
    const char *const *tables[]={NULL,empty,a,b};
    const char *const cases[]={NULL,"","text=A","text=",":", "text=A:","text=A::other=B", "text=one:other=two:level=4",
        "foo:bar:5","text=named:bare","implicit:other=named:third","missing=X","nested=yes","text=one:level=99:other=late",
        "text='part:two':other=next", "text=first\\:second:other=last", "'text'=one:level=4", "te\\xt=one",
        "text=one:bad","=first:other=B","a/b=c"," teXt =value", "text=\xff", "A|B|5",
        "text@left|other@right", "other@'left|right'|level@4",
        "tags='a=one:b=two':text=done", "text=retained:tags='a=one:bad':other=unreached"};
    const char *const separators[][2]={{"=",":"},{"@=","|:"},{"",":"},{"=", ""}};
    for (unsigned i=0;i<sizeof(cases)/sizeof(*cases);i++)
        for (unsigned s=0; s<sizeof(separators)/sizeof(*separators);s++)
            for (unsigned t=0;t<4;t++)
                for (int legacy=0;legacy<=1;legacy++)
                    apply(cases[i],separators[s][0],separators[s][1],tables[t],legacy,0,0);
    const char *partial="text=first:other=second:level=7";
    for (int legacy=0;legacy<2;legacy++)
        for (int m=0;m<5;m++)
            for (int r=0;r<7;r++)
                apply(partial,"=",":",a,legacy,m,r);
    apply(NULL,NULL,NULL,NULL,0,0,0); apply(NULL,NULL,NULL,NULL,1,0,0);
    apply("",NULL,NULL,NULL,0,0,0); apply("",NULL,NULL,NULL,1,0,0);
}
int main(void)
{
    av_log_set_level(AV_LOG_DEBUG); av_log_set_callback(log_option);
    split_cases(); set_cases(); return 0;
}
