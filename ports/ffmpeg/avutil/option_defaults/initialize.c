/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/channel_layout.h"
#include "libavutil/dict.h"
#include "libavutil/intfloat.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include <inttypes.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>

typedef struct Fields {
    const AVClass *cls;
    int i, readonly, bad, w, h, fmt;
    int64_t duration;
    double d;
    float f;
    AVRational aspect, rate;
    char *text;
    uint8_t *bin;
    int bin_size;
    AVDictionary *dict;
    uint8_t color[4];
    AVChannelLayout layout;
    int *array;
    unsigned count;
} Fields;
static const AVOptionArrayDef arr = {.def="1:2:17",.sep=':'};
#define O(n, t, field, member, value, lo, hi, flags) \
    {n,NULL,offsetof(Fields,field),t,{.member=value},lo,hi,flags}
static const AVOption options[]={
    O("i",AV_OPT_TYPE_INT,i,i64,-17,-100,100,1),
    O("ro",AV_OPT_TYPE_INT,readonly,i64,81,0,100,1|AV_OPT_FLAG_READONLY),
    O("bad",AV_OPT_TYPE_INT,bad,i64,17,0,3,1),
    O("const",AV_OPT_TYPE_CONST,readonly,i64,99,0,100,0),
    O("dur",AV_OPT_TYPE_DURATION,duration,i64,9007199254740993LL,0,1.0e17,2),
    O("d",AV_OPT_TYPE_DOUBLE,d,dbl,0.125,-5,5,3),
    O("f",AV_OPT_TYPE_FLOAT,f,dbl,2.75,-5,5,2),
    O("aspect",AV_OPT_TYPE_RATIONAL,aspect,dbl,1.0/3,-7,9,1),
    O("rate",AV_OPT_TYPE_VIDEO_RATE,rate,str,"30000/1001",0,120,2),
    O("image",AV_OPT_TYPE_IMAGE_SIZE,w,str,"320x200",0,100000,2),
    O("fmt",AV_OPT_TYPE_PIXEL_FMT,fmt,i64,5,-1,200,1),
    O("s",AV_OPT_TYPE_STRING,text,str,"value",0,0,1),
    O("b",AV_OPT_TYPE_BINARY,bin,str,"3afd01",0,0,2),
    O("dict",AV_OPT_TYPE_DICT,dict,str,"a=b:c=one",0,0,2),
    O("color",AV_OPT_TYPE_COLOR,color,str,"red@0.5",0,0,1),
    O("layout",AV_OPT_TYPE_CHLAYOUT,layout,str,"5.1",0,0,2),
    O("array",AV_OPT_TYPE_INT|AV_OPT_TYPE_FLAG_ARRAY,array,arr,&arr,-99,99,2),
    {NULL}
};
static const AVClass cls={.class_name="defaults",.option=options,.version=LIBAVUTIL_VERSION_INT};
static void state(const Fields *o)
{
    printf("%d %d %d %d %d %d %"PRId64" %016"PRIx64" %08"PRIx32" %d/%d %d/%d %s %d",
           o->i,o->readonly,o->bad,o->w,o->h,o->fmt,o->duration,av_double2int(o->d),
           av_float2int(o->f),o->aspect.num,o->aspect.den,o->rate.num,o->rate.den,
           o->text ? o->text : "-",o->bin_size);
    for(int i=0;i<o->bin_size;i++) printf(" %02x",o->bin[i]);
    const AVDictionaryEntry *entry=NULL;
    while((entry=av_dict_iterate(o->dict,entry))) printf(" %s=%s",entry->key,entry->value);
    printf(" %02x%02x%02x%02x %d/%d %u",o->color[0],o->color[1],o->color[2],o->color[3],
           o->layout.order,o->layout.nb_channels,o->count);
    for(unsigned i=0;i<o->count;i++) printf(" %d",o->array[i]);
    for (const AVOption *opt = options; opt->name; ++opt)
        printf(" %d", av_opt_is_set_to_default((void *)o, opt));
    putchar('\n');
}
static void comparisons(void)
{
    Fields obj = {.cls=&cls};
    av_opt_set_defaults(&obj);
    const char *texts[] = {NULL, "", "none", "red", "invalid", "zz", "3afd01", "3aFD01", "value",
                           "5.1", "320x200", "30000/1001", "c=one:a=b", "a=b:c=one"};
    for (const AVOption *opt = options; opt->name; opt++) {
        if (opt->type != AV_OPT_TYPE_STRING && opt->type != AV_OPT_TYPE_BINARY &&
            opt->type != AV_OPT_TYPE_IMAGE_SIZE && opt->type != AV_OPT_TYPE_VIDEO_RATE &&
            opt->type != AV_OPT_TYPE_COLOR && opt->type != AV_OPT_TYPE_DICT &&
            opt->type != AV_OPT_TYPE_CHLAYOUT)
            continue;
        AVOption field = *opt;
        printf("%s", opt->name);
        for (unsigned i=0; i<sizeof(texts)/sizeof(*texts); i++) {
            field.default_val.str = texts[i];
            printf(" %d", av_opt_is_set_to_default(&obj,&field));
        }
        putchar('\n');
    }
    AVOption scalar = *av_opt_find(&obj, "aspect", NULL, 0, 0);
    const AVRational values[] = {{1,3},{-1,-3},{0,0},{1,0},{-1,0},{0,1}};
    for (unsigned i=0; i<sizeof(values)/sizeof(*values); i++) {
        obj.aspect = values[i];
        printf("ratio %d %d\n", av_opt_is_set_to_default(&obj,&scalar),
               av_opt_is_set_to_default_by_name(&obj, "aspect", 0));
    }
    AVOption collection = *av_opt_find(&obj, "array", NULL, 0, 0);
    const char *arrays[] = {NULL, "", "1:2:17", "1:2:18"};
    for (unsigned i=0; i<sizeof(arrays)/sizeof(*arrays); i++) {
        AVOptionArrayDef value = {.def=arrays[i], .sep=':'};
        collection.default_val.arr = &value;
        printf("array %d\n", av_opt_is_set_to_default(&obj,&collection));
    }
    collection.default_val.arr = &arr;
    av_max_alloc(1);
    printf("cannot allocate %d %d\n",av_opt_is_set_to_default(&obj,&collection),
           av_opt_is_set_to_default_by_name(&obj,"b",0));
    av_max_alloc(SIZE_MAX);
    scalar.type = (enum AVOptionType)101;
    printf("unknown %d handles %d %d\n",av_opt_is_set_to_default(&obj,&scalar),
           av_opt_is_set_to_default(NULL,&scalar),av_opt_is_set_to_default(&obj,NULL));
    av_opt_free(&obj);
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    comparisons();
    const int masks[][2]={{0,0},{1,1},{2,2},{3,3},{3,1},{3,2},{3,0},{0,1},{-1,1},{AV_OPT_FLAG_READONLY,AV_OPT_FLAG_READONLY}};
    for(unsigned i=0;i<sizeof(masks)/sizeof(*masks);i++) {
        Fields o={.cls=&cls,.i=32,.readonly=45,.bad=33,.w=17,.h=19,.fmt=-8,.duration=-43,
                  .d=-1.5,.f=-2.5f,.aspect={3,7},.rate={17,19},.text=av_strdup("initial")};
        av_opt_set_defaults2(&o,masks[i][0],masks[i][1]);state(&o);
        av_opt_set_defaults(&o);state(&o);
        av_opt_set_defaults2(&o,masks[i][0],masks[i][1]);state(&o);
        av_opt_free(&o);
    }
}
