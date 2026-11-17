/* SPDX-License-Identifier: LGPL-2.1-or-later */
#undef NDEBUG
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavutil/crc.h"
#include "libavutil/log.h"
#include "libavutil/intreadwrite.h"
#define CACHED_BITSTREAM_READER !ARCH_X86_32
#define BITSTREAM_READER_LE
#include "libavcodec/tak.h"
#define avpriv_tak_parse_streaminfo checked_stream
#define ff_tak_decode_frame_header checked_frame
#define ff_tak_check_crc checked_crc
#include "tak_adapter.h"
#undef avpriv_tak_parse_streaminfo
#undef ff_tak_decode_frame_header
#undef ff_tak_check_crc

static uint32_t state = 19937;
static uint32_t word(void)
{
    state ^= state << 13; state ^= state >> 17; state ^= state << 5;
    return state;
}

static void put(uint8_t *data, unsigned *at, uint64_t value, unsigned width)
{
    for (unsigned n = 0; n < width; n++, (*at)++)
        data[*at / 8] |= ((value >> n) & 1) << (*at % 8);
}

int main(void)
{
    uint8_t data[160 + AV_INPUT_BUFFER_PADDING_SIZE], info[64 + AV_INPUT_BUFFER_PADDING_SIZE];
    unsigned headers = 0, accepted = 0, streams = 0, crcs = 0;
    av_log_set_level(AV_LOG_QUIET);
    for (unsigned k = 0; k < 16384; k++) {
        unsigned start = k % 9, pos = start, ip = 0, flags = k % 8;
        memset(data, 0, sizeof(data)); memset(info, 0, sizeof(info));
        put(data, &pos, k%17 ? 0xa0ff : 0xa0fe, 16);
        put(data, &pos, flags, 3);
        put(data, &pos, word(), 21);
        if (flags & 1) { put(data,&pos,word(),14); put(data,&pos,0,2); }
        unsigned ch = 1 + k % 16;
        put(info,&ip,word(),6); put(info,&ip,word(),4); put(info,&ip,k%16,4);
        put(info,&ip,((uint64_t)word()<<4) | (k&15),35);
        put(info,&ip,word(),3); put(info,&ip,k%3 ? (k%200001) : 42000,18);
        put(info,&ip,k%32,5); put(info,&ip,ch-1,4);
        int extra = k & 2, mapped = k & 4;
        put(info,&ip,!!extra,1);
        if (extra) {
            put(info,&ip,word(),5); put(info,&ip,!!mapped,1);
            if (mapped) for (unsigned i=0;i<ch;i++) put(info,&ip,word(),6);
        }
        if (flags & 2) {
            for (unsigned i=0;i<ip;i++) put(data,&pos,info[i/8] >> (i%8),1);
            unsigned ext = (k & 8) ? 1 : 0;
            put(data,&pos,ext,6); if (ext) put(data,&pos,word(),25);
            pos = (pos + 7) & ~7u;
        }
        put(data,&pos,word(),24);
        unsigned len=(pos+7)/8, ilen=(ip+7)/8;
        if (k%3 == 1) len = word() % (len+1);
        if (k%3 == 2) ilen = word() % (ilen+1);
        memset(data+len,0,sizeof(data)-len); memset(info+ilen,0,sizeof(info)-ilen);
        TAKStreamInfo a,b;
        memset(&a,0xa5,sizeof(a));memset(&b,0xa5,sizeof(b));
        int sa=avpriv_tak_parse_streaminfo(&a,info,ilen), sb=checked_stream(&b,info,ilen);
        if (sa!=sb || memcmp(&a,&b,sizeof(a))) {
            fprintf(stderr,"stream mismatch %u length %u status %d/%d\n",k,ilen,sa,sb);
            return 1;
        }
        streams++;
        memset(&a,0xa5,sizeof(a));memset(&b,0xa5,sizeof(b));
        GetBitContext ga,gb;
        assert(!init_get_bits8(&ga,data,len) && !init_get_bits8(&gb,data,len));
        if (start) { skip_bits_long(&ga,start); skip_bits_long(&gb,start); }
        sa=ff_tak_decode_frame_header(NULL,&ga,&a,0);sb=checked_frame(NULL,&gb,&b,0);
        if (sa!=sb || memcmp(&a,&b,sizeof(a)) || get_bits_count(&ga)!=get_bits_count(&gb)) {
            fprintf(stderr,"frame mismatch %u length %u flags %u status %d/%d cursor %d/%d\n",
                    k,len,flags,sa,sb,get_bits_count(&ga),get_bits_count(&gb));
            return 2;
        }
        assert(get_bits1(&ga)==get_bits1(&gb) && get_bits(&ga,13)==get_bits(&gb,13));
        headers++; accepted += sa==0;
        len=k%120;
        for (unsigned i=0;i<len;i++) data[i]=word();
        if (len>=4 && (k&1)) AV_WB24(data+len-3,av_crc(av_crc_get_table(AV_CRC_24_IEEE),0xce04b7,data,len-3));
        assert(ff_tak_check_crc(data,len)==checked_crc(data,len));
        crcs++;
    }
    printf("%u stream parameters, %u frame headers (%u accepted), %u checksums\n",streams,headers,accepted,crcs);
    return 0;
}
