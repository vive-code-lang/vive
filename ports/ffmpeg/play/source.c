#define _POSIX_C_SOURCE 200809L
#include "source.h"
#include "pull.h"
#include "../media.h"
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

bool vive_wav_container_start(const uint8_t*,size_t,uint64_t,uint64_t*,uint64_t*);
bool vive_wav_ds64_size(const uint8_t*,size_t,uint64_t*);
bool vive_wav_ds64(const uint8_t*,size_t,uint64_t,uint64_t,uint64_t*,uint64_t*,uint64_t*,uint64_t*);
bool vive_wav_stream_step(const uint8_t*,size_t,uint8_t*,size_t,uint64_t,uint64_t,uint64_t,
                          uint64_t,uint64_t,uint64_t*,uint64_t*,uint64_t*,uint64_t*,uint64_t*);
bool vive_wav_wire_audio(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*,uint64_t*);
bool vive_wav_format_layout(const uint8_t*,size_t,uint64_t,uint64_t,uint64_t*,uint64_t*,uint64_t*,uint64_t*,uint64_t*);
bool vive_wav_rifx_format(const uint8_t*,size_t,uint64_t,uint64_t,uint64_t,uint64_t*,uint64_t*,uint64_t*,uint64_t*,uint64_t*);

enum { SKIP, FORMAT, DATA, END, SAVE, DRAIN_EOF };
enum { RIFF, RF64, BW64, RIFX };

static bool transfer(FILE *in, FILE *out, uint64_t size,bool streaming) {
    if (!streaming && !out && size <= INT64_MAX && !fseeko(in,(off_t)size,SEEK_CUR)) return true;
    uint8_t b[8192];
    while (size) {
        size_t n = size < sizeof b ? (size_t)size : sizeof b;
        if (play_read(in,b,n,streaming) != (ssize_t)n || (out && fwrite(b,1,n,out) != n)) return false;
        size -= n;
    }
    return true;
}

static bool reserve(uint8_t **p, size_t *cap, size_t n) {
    if (n <= *cap) return true;
    uint8_t *next = realloc(*p,n);
    if (!next) return false;
    *p = next; *cap = n;
    return true;
}

static bool data(struct PlaySource *s, uint64_t wire, uint64_t pad, bool replay) {
    uint64_t unit;
    if (s->tag != 1 || !s->channels || s->align % s->channels ||
        !vive_wav_wire_audio(s->kind,0,s->samples64,s->tag,s->channels,s->align,wire,&s->remaining,&unit)) return false;
    s->bits = s->align / s->channels * 8;
    if (s->bits != 8 && s->bits != 16 && s->bits != 24 && s->bits != 32) return false;
    if (s->seekable && s->first_data < 0 && !replay) {
        s->first_data = ftello(s->file);
        s->first_wire = s->remaining;
        s->first_left=s->left; s->first_seen=s->seen; s->first_pad=pad;
    }
    s->pad = pad; s->active = true; s->replay = replay;
    return true;
}

/* All chunk tags, wire sizes, flags, sample layout and RF64/BW64 lengths come
 * from the shared checked WAVE scanner. This adapter owns stream I/O only. */
static bool next_data(struct PlaySource *s) {
    uint8_t header[8], fmt[42], table[1];
    while (!s->finished) {
        ssize_t got = s->left ? play_read(s->file,header,sizeof header,!s->seekable) : 0;
        if(got<0) return false;
        size_t n=(size_t)got;
        uint64_t act, len, pad, next, flags, mask;
        if (!vive_wav_stream_step(header,n,table,0,s->kind,0,s->left,s->seen,
                s->data64,&act,&len,&pad,&next,&flags)) return false;
        s->left=next; s->seen=flags;
        if (act == END || act == DRAIN_EOF) { s->finished=true; return true; }
        if (act == DATA) return data(s,len,pad,false);
        if (act == FORMAT) {
            n = len < sizeof fmt ? (size_t)len : sizeof fmt;
            if (play_read(s->file,fmt,n,!s->seekable)!=(ssize_t)n) return false;
            bool parsed = s->kind == RIFX ?
                vive_wav_rifx_format(fmt,n,0,len,0,&s->tag,&s->channels,&s->rate,&s->align,&mask) :
                vive_wav_format_layout(fmt,n,0,len,&s->tag,&s->channels,&s->rate,&s->align,&mask);
            if (!parsed || !transfer(s->file,NULL,len-n+pad,!s->seekable)) return false;
            if (s->saved) {
                if (fseeko(s->saved,0,SEEK_SET)) return false;
                return data(s,s->saved_wire,0,true);
            }
        } else if (act == SAVE) {
            if (s->saved || !(s->saved=tmpfile()) || !transfer(s->file,s->saved,len,!s->seekable) ||
                !transfer(s->file,NULL,pad,!s->seekable)) return false;
            s->saved_wire=len;
        } else if (!transfer(s->file,NULL,len+pad,!s->seekable)) return false;
    }
    return true;
}

static bool open_wave(struct PlaySource *s) {
    uint8_t head[12], ds[28]; uint64_t n, rows;
    if (fread(head,1,sizeof head,s->file)!=sizeof head ||
        !vive_wav_container_start(head,sizeof head,0,&s->kind,&s->left)) return false;
    if (s->kind==RF64 || s->kind==BW64) {
        if (fread(head,1,8,s->file)!=8 || !vive_wav_ds64_size(head,8,&n)) return false;
        size_t got=n<sizeof ds?(size_t)n:sizeof ds;
        if (fread(ds,1,got,s->file)!=got ||
            !vive_wav_ds64(ds,got,n,0,&s->left,&s->data64,&s->samples64,&rows) ||
            !transfer(s->file,NULL,n-got+(n&1),!s->seekable)) return false;
    }
    return next_data(s) && s->active;
}

bool play_source_open(struct PlaySource *s, FILE *input, const char *format) {
    struct stat st;
    *s = (struct PlaySource){.file=input,.first_data=-1};
    if (fstat(fileno(input),&st) || setvbuf(input,NULL,_IONBF,0)) return false;
    s->seekable=S_ISREG(st.st_mode);
    if (!format && s->seekable) {
        uint8_t magic[4];
        if (pread(fileno(input),magic,sizeof magic,0)==4 && !memcmp(magic,"fLaC",4)) format="flac";
    }
    if (format && !strcmp(format,"flac")) {
        if (!flac_reader_open(&s->flac,input)) return false;
        s->compressed=true; s->rate=s->flac.rate; s->channels=s->flac.channels;
        s->bits=s->flac.bps<=16?16:32;
        return true;
    }
    return (!format || !strcmp(format,"wav")) && open_wave(s);
}

static bool samples(struct PlaySource *s, const uint8_t *src, size_t len, const uint8_t **pcm, size_t *bytes) {
    size_t count = len/(s->bits/8);
    if (count > SIZE_MAX/2 || !reserve(&s->pcm,&s->pcm_cap,count*2)) return false;
    uint64_t written;
    if (!vive_wav_pcm_convert(src,len,s->pcm,s->pcm_cap,s->bits,16,&written)) return false;
    *pcm=s->pcm; *bytes=(size_t)written;
    return true;
}

bool play_source_packet(struct PlaySource *s, uint64_t packet_frames, const uint8_t **pcm,
                        size_t *bytes, uint64_t *first) {
    *first=s->frame;
    if (s->pending) {
        *pcm=s->pending; *bytes=s->pending_bytes; s->pending=NULL;
    } else if (s->compressed) {
        const uint8_t *data; size_t n;
        if (!flac_reader_frame(&s->flac,&data,&n)) return false;
        if (!n) { *pcm=NULL; *bytes=0; return true; }
        if (!samples(s,data,n,pcm,bytes)) return false;
    } else {
        for (;;) {
            if (!s->active && !next_data(s)) return false;
            if (!s->active) { *pcm=NULL; *bytes=0; return true; }
            if (s->remaining) break;
            if (s->replay) { fclose(s->saved); s->saved=NULL; }
            else if (!transfer(s->file,NULL,s->pad,!s->seekable)) return false;
            s->active=false;
        }
        size_t wanted=(size_t)packet_frames*(size_t)s->align;
        if (s->remaining < wanted) wanted=(size_t)s->remaining;
        if (!reserve(&s->wire,&s->wire_cap,wanted)) return false;
        FILE *in=s->replay?s->saved:s->file;
        ssize_t got=play_read(in,s->wire,wanted,!s->seekable && !s->replay);
        if(got<0 || (size_t)got%s->align) return false;
        size_t n=(size_t)got;
        if (!n) {
            if (s->remaining != UINT64_MAX) return false;
            s->finished=true; s->active=false; *pcm=NULL; *bytes=0; return true;
        }
        if (s->remaining!=UINT64_MAX) s->remaining-=n;
        if (!samples(s,s->wire,n,pcm,bytes)) return false;
    }
    s->frame += *bytes/(2*s->channels);
    return true;
}

bool play_source_seek(struct PlaySource *s, uint64_t target, uint64_t packet_frames) {
    if (!s->compressed) {
        uint64_t extent=UINT64_MAX;
        if(s->first_data>=0 && !s->first_left) extent=s->first_wire;
        else if(!s->frame && !s->left) extent=s->remaining;
        if(extent!=UINT64_MAX && !vive_play_wave_seek_bound(target,extent/s->align,packet_frames,&target))
            return false;
    }
    if (!s->compressed && s->seekable && s->first_data >= 0 && s->first_wire != UINT64_MAX &&
        target <= s->first_wire/s->align && target <= (uint64_t)(INT64_MAX-s->first_data)/s->align) {
        if (fseeko(s->file,s->first_data+(off_t)(target*s->align),SEEK_SET)) return false;
        s->frame=target; s->remaining=s->first_wire-target*s->align;
        s->left=s->first_left; s->seen=s->first_seen; s->pad=s->first_pad;
        s->active=true; s->finished=false; s->replay=false; s->pending=NULL;
        return true;
    }
    if (target < s->frame) return false;
    while (s->frame < target) {
        const uint8_t *pcm; size_t bytes; uint64_t first;
        if (!play_source_packet(s,packet_frames,&pcm,&bytes,&first)) return false;
        if (!bytes) return true;
        if (target < s->frame) {
            size_t skip=(size_t)(target-first)*2*s->channels;
            s->pending=pcm+skip; s->pending_bytes=bytes-skip; s->frame=target;
        }
    }
    return true;
}

void play_source_close(struct PlaySource *s) {
    free(s->wire); free(s->pcm);
    if (s->saved) fclose(s->saved);
    if (s->compressed) flac_reader_close(&s->flac);
}
