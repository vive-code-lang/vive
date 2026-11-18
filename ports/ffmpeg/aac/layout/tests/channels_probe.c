/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#define USE_FIXED 1
#include "config.h"
#include "libavcodec/aac/aacdec.h"
#include "libavcodec/aac/aacdec_tab.h"
#include "libavutil/avassert.h"
#include "vive_aac_layout.h"

#define TAGS (4 * MAX_ELEM_ID)
typedef uint8_t Layout[TAGS][3];
static uint32_t seed = 0x54a87943;
static unsigned draw(unsigned n)
{
    seed ^= seed << 13; seed ^= seed >> 17; seed ^= seed << 5;
    return seed % n;
}

typedef struct Observation {
    char events[600];
    size_t bytes;
    int fail, alter, tags;
    AACDecContext *ac;
    uint8_t (*layout)[3];
} Observation;
static Observation *trace;
static void note(const char *fmt, ...)
{
    va_list ap;
    va_start(ap,fmt);
    trace->bytes += vsnprintf(trace->events + trace->bytes, sizeof(trace->events) - trace->bytes,fmt,ap);
    va_end(ap);
    av_assert0(trace->bytes < sizeof(trace->events));
}
static void log_message(void *ctx, int level, const char *fmt, ...)
{
    va_list ap;
    note("L(%d,%d,%u,%d,%d,%d)",level,trace->tags,trace->ac->warned_71_wide,
         trace->ac->warned_remapping_once,trace->ac->tags_mapped,trace->layout[2][2]);
    va_start(ap,fmt);
    trace->bytes += vsnprintf(trace->events + trace->bytes,sizeof(trace->events)-trace->bytes,fmt,ap);
    va_end(ap);
}
static int push_trial(AACDecContext *ac)
{
    note("P(%d)", ac->oc[1].m4ac.chan_config);
    return 1;
}
static int output_trial(AACDecContext *ac, uint8_t layout[TAGS][3], int tags, enum OCStatus oc, int frame)
{
    note("T(%d,%d,%d)",tags,oc,frame);
    for (int i=0;i<tags;i++)
        note("/%d,%d,%d",layout[i][0],layout[i][1],layout[i][2]);
    ac->oc[1].m4ac.sbr = trace->alter - 1;
    ac->tags_mapped = trace->alter;
    return trace->fail ? AVERROR(ENOMEM) : 0;
}

#define av_log log_message
#define push_output_configuration push_trial
#define ff_aac_output_configure output_trial
#define count_channels stock_count
#define sniff_channel_order stock_order
#define ff_aac_set_default_channel_config stock_default
#define ff_aac_get_che stock_element
#include "stock_channels.h"
#undef count_channels
#undef sniff_channel_order
#undef ff_aac_set_default_channel_config
#undef ff_aac_get_che
#define ff_aac_set_default_channel_config candidate_default
#define ff_aac_get_che candidate_element
#include "vive_aac_layout_order_adapter.h"
#include "vive_aac_layout_mapping_adapter.h"
#undef av_log

static int check_order(Layout src, int tags)
{
    static uint8_t reversed[sizeof(ff_aac_channel_map)];
    uint8_t work[TAGS * 12];
    Layout expected, actual;
    memcpy(expected,src,sizeof(expected));
    memcpy(actual,src,sizeof(actual));
    if (tags >= 0 && tags <= TAGS)
        av_assert0(stock_count(src,tags) == count_channels(src,tags));
    uint64_t mask = stock_order(expected,tags), other = sniff_channel_order(actual,tags);
    av_assert0(mask == other && !memcmp(expected,actual,sizeof(actual)));
    if (!reversed[0] && !reversed[1]) {
        const uint8_t *native = (const uint8_t *)ff_aac_channel_map;
        for (int i=0;i<sizeof(reversed);i+=2) {
            reversed[i]=native[i+1]; reversed[i+1]=native[i];
        }
    }
    memcpy(actual,src,sizeof(actual));
    av_assert0(vive_aac_layout_order((uint8_t *)actual,sizeof(actual),work,sizeof(work),reversed,
                sizeof(reversed),tags,!HAVE_BIGENDIAN,AV_CH_LAYOUT_22POINT2,&other));
    av_assert0(mask == other && !memcmp(expected,actual,sizeof(actual)));
    return mask == AV_CH_LAYOUT_22POINT2;
}

static unsigned try_layouts(unsigned *surround)
{
    unsigned total = 0;
    for (int i=0;i<30000;i++) {
        Layout l;
        memset(l,0xd9,sizeof(l));
        int tags = 0;
        if (i % 3 == 0) {
            int cfg = 1 + draw(14);
            for (int t=0;t<ff_tags_per_config[cfg];t++) {
                const uint8_t *entry = ff_aac_channel_layout_map[cfg-1][t];
                int both = entry[0] == TYPE_CPE && i % 9 && draw(2);
                for (int n=0;n<=both;n++) {
                    l[tags][0] = both ? TYPE_SCE : entry[0];
                    l[tags][1] = draw(16);
                    l[tags++][2] = entry[2];
                }
            }
        } else {
            int layers = 1 + draw(3);
            for (int j=0;j<layers;j++)
                for (int pos=1;pos<=4;pos++) {
                    int n = draw(5);
                    for (int k=0;k<n;k++) {
                        l[tags][0] = pos == 4 ? TYPE_LFE : draw(2);
                        l[tags][1] = draw(16);
                        l[tags++][2] = pos;
                    }
                }
            if (i & 1) {
                l[tags][0] = TYPE_CCE; l[tags][1] = 2; l[tags++][2] = AAC_CHANNEL_CC;
            }
        }
        *surround += check_order(l,tags);
        total++;
    }
    Layout last = {{0}};
    check_order(last,-1); check_order(last,TAGS+1);
    return total+2;
}

static AACDecContext dec[2];
static AVCodecContext av[2];
static ChannelElement elements[4][MAX_ELEM_ID];
static ChannelElement *initial[4][MAX_ELEM_ID];
static unsigned defaults(void)
{
    unsigned calls = 0;
    for (int cfg=-2;cfg<19;cfg++) for (int strict=-3;strict<=3;strict++)
        for (int attached=0;attached<=1;attached++) for (int seen=0;seen<3;seen++) {
            Layout rows[2]; Observation o[2]={{0}}; int rc[2];
            memset(rows,0xaf,sizeof(rows));
            for (int v=0;v<2;v++) {
                trace=&o[v]; trace->tags=-23; trace->ac=&dec[v]; trace->layout=rows[v];
                dec[v].warned_71_wide = seen==2 ? UINT_MAX : seen;
                av[v].strict_std_compliance=strict;
                rc[v]=(v ? candidate_default : stock_default)(attached ? &dec[v] : NULL, &av[v],
                                                               rows[v], &trace->tags, cfg);
            }
            av_assert0(rc[0]==rc[1] && o[0].tags==o[1].tags && !memcmp(rows[0],rows[1],sizeof(Layout))
                       && dec[0].warned_71_wide==dec[1].warned_71_wide && !strcmp(o[0].events,o[1].events));
            calls++;
        }
    return calls;
}

static unsigned lookups(unsigned *found, unsigned *trials)
{
    unsigned calls=0;
    static Layout log_layout;
    for(int type=0;type<4;type++) for(int id=0;id<MAX_ELEM_ID;id++)
        initial[type][id]=&elements[(type+1)%4][id];
    for(int cfg=0;cfg<17;cfg++) for(int mapped=-1;mapped<=18;mapped++)
        for(int type=0;type<4;type++) for(int id_case=0;id_case<=16;id_case++) {
            int id=id_case==16 ? MAX_ELEM_ID-1 : id_case;
            Observation o[2]={{0}};
            ChannelElement *r[2];
            unsigned fail=draw(2), alter=draw(3), warned=draw(3)==0;
            for(int v=0;v<2;v++) {
                AACDecContext *d=&dec[v];
                d->avctx=&av[v]; d->oc[1].m4ac.chan_config=cfg; d->oc[1].m4ac.sbr=1;
                d->oc[1].m4ac.ps=7; d->tags_mapped=mapped; d->warned_remapping_once=warned;
                memcpy(d->tag_che_map,initial,sizeof(initial));
                for(int k=0;k<4;k++) for(int j=0;j<MAX_ELEM_ID;j++)
                    d->che[k][j] = j==3 ? NULL : &elements[k][j];
                trace=&o[v]; trace->fail=fail; trace->alter=alter; trace->ac=d; trace->layout=log_layout;
                r[v]=(v ? candidate_element : stock_element)(d,type,id);
            }
            av_assert0(r[0]==r[1] && dec[0].oc[1].m4ac.chan_config==dec[1].oc[1].m4ac.chan_config
                       && dec[0].oc[1].m4ac.ps==dec[1].oc[1].m4ac.ps && dec[0].tags_mapped==dec[1].tags_mapped
                       && dec[0].warned_remapping_once==dec[1].warned_remapping_once
                       && !memcmp(dec[0].tag_che_map,dec[1].tag_che_map,sizeof(initial))
                       && !strcmp(o[0].events,o[1].events));
            *found += !!r[0];
            *trials += !!strchr(o[0].events,'P');
            calls++;
        }
    return calls;
}

int main(void)
{
    unsigned surround=0, found=0, trials=0;
    unsigned layouts=try_layouts(&surround), cfg=defaults(), elements=lookups(&found,&trials);
    printf("layouts=%u complete_22point2=%u defaults=%u lookups=%u found=%u trial_callbacks=%u\n",
           layouts,surround,cfg,elements,found,trials);
    return 0;
}
