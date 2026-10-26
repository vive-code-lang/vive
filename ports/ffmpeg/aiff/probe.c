/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "aiff.h"
#include <inttypes.h>
#include <string.h>

static void quoted(const char *s)
{
    putchar('"');
    for (;*s;++s) {
        unsigned c=(unsigned char)*s;
        if (c=='"' || c=='\\') printf("\\%c",c);
        else if (c<32) printf("\\u%04x",c);
        else putchar((int)c);
    }
    putchar('"');
}

struct Projection { bool comma, raw; };

static bool packet(void *ctx, const struct AiffInfo *s, const uint8_t *data, size_t size,
                   uint64_t pos, uint64_t pts, uint64_t duration)
{
    struct Projection *p=ctx; (void)s; (void)data;
    printf("%s{\"stream_index\":0",p->comma ? "," : "");
    if (!p->raw) printf(",\"pts\":%"PRIu64",\"dts\":%"PRIu64,pts,pts);
    printf(",\"duration\":%"PRIu64
           ",\"size\":\"%zu\",\"pos\":\"%"PRIu64"\",\"flags\":\"%s\"}",duration,size,pos,p->raw ? "___" : "K__");
    p->comma=true;
    return !ferror(stdout);
}

static int probe(const char *src, bool raw)
{
    static const char *names[]={"","pcm_s8","pcm_s16be","pcm_s24be","pcm_s32be","pcm_s16le","pcm_u8","pcm_f32be","pcm_f64be"};
    static const char *layouts[]={"","","","2.1","4.0","5.0(side)","5.1(side)","6.1","8 channels (FL+FR+FC+LFE+SL+SR+BL+BR)"};
    static const char *keys[]={"title","author","copyright","comment"};
    FILE *input=!strcmp(src,"-") || !strcmp(src,"pipe:0") ? stdin : fopen(src,"rb");
    if (!input) return 1;
    struct AiffInfo s={0};
    struct Projection projection={.raw=raw};
    fputs("{\"packets\":[",stdout);
    const char *error=aiff_demux(input,&s,packet,&projection);
    if (input!=stdin) fclose(input);
    if (!error) {
        printf("],\"streams\":[{\"index\":0,\"codec_name\":\"%s\",\"codec_type\":\"audio\",\"codec_tag_string\":",names[s.codec]);
        if (s.tag) printf("\"%c%c%c%c\"", (int)(s.tag>>24),(int)(s.tag>>16)&255,(int)(s.tag>>8)&255,(int)s.tag&255);
        else fputs("\"[0][0][0][0]\"",stdout);
        printf(",\"sample_rate\":\"%"PRIu64"\",\"channels\":%"PRIu64",\"bits_per_sample\":%"PRIu64
               ",\"time_base\":\"1/%"PRIu64"\",\"start_pts\":0,\"bit_rate\":\"%"PRIu64"\"",
               s.rate,s.channels,s.bits,s.rate,s.rate*s.align*8);
        printf(",\"duration_ts\":%"PRIu64,s.frames);
        if (s.frames) printf(",\"nb_frames\":\"%"PRIu64"\"",s.frames);
        if (s.layout_channels) printf(",\"channel_layout\":\"%s\"",layouts[s.layout_channels]);
        fputs("}],\"format\":{\"format_name\":\"aiff\",\"format_long_name\":\"Audio IFF\"",stdout);
        bool comma=false;
        for (unsigned i=0;i<4;++i) if (s.text[i]) {
            fputs(comma ? "," : ",\"tags\":{",stdout);
            quoted(keys[i]); putchar(':'); quoted(s.text[i]); comma=true;
        }
        if (comma) putchar('}');
        fputs("}}\n",stdout);
    } else fprintf(stderr,"AIFF: %s\n",error);
    aiff_clear(&s);
    return error!=NULL;
}

int main(int argc, char **argv)
{
    if (argc==3 && (!strcmp(argv[1],"--probe") || !strcmp(argv[1],"--probe-raw")))
        return probe(argv[2],!strcmp(argv[1],"--probe-raw"));
    return vive_aiff_command(argc,argv);
}
