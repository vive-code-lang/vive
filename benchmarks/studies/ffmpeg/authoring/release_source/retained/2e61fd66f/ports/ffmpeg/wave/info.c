/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "info.h"
#include "../media.h"
#include <stdlib.h>
#include <string.h>

extern bool vive_probe_wave_tag(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_wav_info_next(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_wav_info_header(uint8_t *,size_t,uint64_t,uint64_t *);
extern bool vive_wav_info_list(uint8_t *,size_t,uint64_t *);
extern bool vive_wav_info_item(uint8_t *,size_t,uint64_t,const uint8_t *,size_t,const uint8_t *,size_t,uint64_t *);

/* FFmpeg writes this RIFF vocabulary in order. Bit-exact output drops ISFT
   (the muxer identification). The two accepted track tags share IPRT. */
static const char keys[]="IARLIARTIAS1IAS2IAS3IAS4IAS5IAS6IAS7IAS8IAS9ICMSICMTICOPICRDICRPIDIMIDPIIENGIGNRIKEYILGTILNGIMEDINAMIPLTIPRDIPRTISBJISFTISHPISMPISRCISRFITCH";
enum { COUNT=(sizeof keys-1)/4 };

bool wave_tags_collect(struct WaveTags *tags, const uint8_t *src, size_t size, uint64_t pos, uint64_t end)
{
    while (pos<end) {
        const uint8_t *key=src+pos;
        uint64_t at, length;
        if (!vive_probe_wave_tag(src,size,pos,end,&pos,&at,&length)) return false;
        if (!memcmp(key,"ISFT",4)) continue;
        if (!memcmp(key,"ITRK",4)) key=(const uint8_t *)"IPRT";
        for (unsigned i=0;i<COUNT;i++) if (!memcmp(key,keys+4*i,4)) {
            if (!tags->values) {
                tags->values=calloc(COUNT,sizeof *tags->values);
                if (!tags->values) return false;
            }
            char *value=malloc((size_t)length+1);
            if (!value) return false;
            memcpy(value,src+at,(size_t)length);
            value[length]=0;
            free(tags->values[i]);
            tags->values[i]=value;
            break;
        }
    }
    return true;
}

bool wave_tags_file(struct WaveTags *tags, const uint8_t *src, size_t size, uint64_t data_at, uint64_t bytes)
{
    uint64_t pos=12,start,end;
    for (;;) {
        if (!vive_wav_info_next(src,size,pos,data_at,bytes,&start,&end,&pos)) return false;
        if (!start) return true;
        if (!wave_tags_collect(tags,src,size,start,end)) return false;
    }
}

static const char *tag_value(const struct WaveTags *tags, unsigned i)
{
    /* libavformat 62.12.101 is the pinned FFmpeg 8.1.1 muxer. */
    if (!tags->bitexact && !memcmp(keys+4*i,"ISFT",4)) return "Lavf62.12.101";
    return tags->values ? tags->values[i] : NULL;
}

bool wave_tags_write(FILE *out, uint8_t *header, size_t header_size, const struct WaveTags *tags)
{
    if (!tags || (tags->bitexact && !tags->values)) return write_bytes(out,header,header_size);
    size_t length=12;
    for (unsigned i=0;i<COUNT;i++) {
        const char *value=tag_value(tags,i);
        if (!value || !*value) continue;
        size_t n=strlen(value)+1;
        length+=8+n+(n&1);
    }
    if (length-8>UINT32_MAX) return false;
    uint8_t *list=malloc(length);
    if (!list) return false;
    uint64_t pos,written;
    bool ok=vive_wav_info_list(list,length,&pos);
    for (unsigned i=0;ok && i<COUNT;i++) {
        const char *value=tag_value(tags,i);
        if (!value || !*value) continue;
        ok=vive_wav_info_item(list,length,pos,(const uint8_t *)keys+4*i,4,(const uint8_t *)value,strlen(value),&pos);
    }
    ok=ok && vive_wav_info_header(header,header_size,length,&written) &&
       write_bytes(out,header,header_size-8) && write_bytes(out,list,length) && write_bytes(out,header+header_size-8,8);
    free(list);
    return ok;
}

void wave_tags_free(struct WaveTags *tags)
{
    if (!tags->values) return;
    for (unsigned i=0;i<COUNT;i++) free(tags->values[i]);
    free(tags->values);
}
