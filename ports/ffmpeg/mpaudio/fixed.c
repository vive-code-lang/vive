/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "fixed.h"
#include <string.h>

/* Immutable, portable numerical data emitted by fixed_tablegen.py. */
extern const uint8_t mpa_small[32768],mpa_shifts[32828],mpa_mantissas[131312],mpa_windows[1280];
#define RO const uint8_t *,size_t
#define RW uint8_t *,size_t
extern bool vive_mp3_hybrid_frame(RO,RO,RO,RO,RO,RO,RO,RO,RO,RW,RW,RW,RW,RW,RW,RW,RW,RW,uint64_t,uint64_t *);
extern bool vive_mp3_pcm_frame(RO,RO,RW,RW,RW,RW,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_mp3_clock(uint64_t,uint64_t,uint64_t *);
extern bool vive_mp3_pcm_channels(RO,RW,uint64_t,uint64_t,uint64_t,uint64_t *);
#undef RO
#undef RW

void mp3_fixed_init(struct Mp3FixedReader *r, FILE *input, bool size_known, uint64_t size)
{
    memset(r,0,sizeof *r);
    r->spectra.raw.input=input;
    r->spectra.raw.allow_short_audio=true;
    r->spectra.seekable=size_known;
    r->spectra.file_size=size;
}

#define VIEW(a) a,sizeof(a)
bool mp3_fixed_next(struct Mp3FixedReader *r, struct Mp3Pcm *frame)
{
    if (r->failed) return false;
    for (;;) {
        struct Mp3Spectrum s;
        if (!mp3_spectrum_next(&r->spectra,&s)) break;
        if (!s.coefficients) { *frame=(struct Mp3Pcm){0}; return true; }
        uint64_t groups;
        if (!vive_mp3_hybrid_frame(r->spectra.raw.packet,(size_t)s.bytes,s.coefficients,(size_t)s.rows*1152,
                VIEW(r->spectra.side),VIEW(r->spectra.scales[0]),VIEW(r->spectra.scales[1]),
                VIEW(mpa_small),VIEW(mpa_shifts),VIEW(mpa_mantissas),VIEW(mpa_windows),VIEW(r->exponents),
                VIEW(r->dequant),VIEW(r->hybrid[0]),VIEW(r->hybrid[1]),VIEW(r->transform),
                VIEW(r->overlap[0]),VIEW(r->overlap[1]),VIEW(r->subband[0]),VIEW(r->subband[1]),s.concealed,&groups)) break;
        unsigned next=r->pcm_bank^1;
        uint64_t left,right,dither;
        if (!vive_mp3_pcm_frame(VIEW(r->subband[0]),VIEW(r->subband[1]),VIEW(r->ring[0]),VIEW(r->ring[1]),
                VIEW(r->synth),VIEW(r->pcm[next]),groups,s.channels,r->synth_offset[0],r->synth_offset[1],r->dither,
                &left,&right,&dither)) break;
        r->synth_offset[0]=left;r->synth_offset[1]=right;r->dither=dither;
        if (!s.samples) {
            ++r->trimmed_packets;
            continue;
        }
        struct Mp3Pcm f={.samples=s.samples,.channels=s.channels,.rate=s.rate,.packet_offset=s.offset};
        uint64_t trim;
        if (!vive_mp3_clock(s.first_sample,s.rate,&trim)) break;
        f.pts=s.pts+trim;
        f.data=r->pcm[next]+(size_t)s.first_sample*s.channels*2;
        f.bytes=s.samples*s.channels*2;
        r->pcm_bank=next;
        *frame=f;
        return true;
    }
    r->failed=true;
    return false;
}


bool mp3_fixed_write(struct Mp3FixedReader *r, const struct Mp3Pcm *first, FILE *output)
{
    struct Mp3Pcm f=*first;
    const uint64_t channels=f.channels, rate=f.rate;
    uint8_t mixed[4608];
    while (f.data) {
        const uint8_t *data=f.data;
        uint64_t bytes=f.bytes;
        if (f.rate!=rate) return false;
        if (f.channels!=channels) {
            if (!vive_mp3_pcm_channels(data,(size_t)bytes,VIEW(mixed),f.samples,f.channels,channels,&bytes)) return false;
            data=mixed;
        }
        if (fwrite(data,1,(size_t)bytes,output)!=bytes || fflush(output) || !mp3_fixed_next(r,&f)) return false;
    }
    return true;
}
