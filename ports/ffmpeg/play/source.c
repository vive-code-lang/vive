#define _POSIX_C_SOURCE 200809L
#include "source.h"
#include "pull.h"
#include "../media.h"
#include <stdlib.h>
#include <sys/stat.h>
#include <unistd.h>

bool vive_ffplay_input_open(uint64_t,uint8_t*,size_t,uint8_t*,size_t,uint64_t,uint64_t,uint64_t*,uint64_t*,uint64_t*);
bool vive_ffplay_input_packet(uint64_t,uint8_t*,size_t,uint8_t*,size_t,uint64_t,uint64_t,
                            uint64_t,uint64_t,uint64_t*,uint64_t*,uint64_t*);
bool vive_ffplay_input_seek(uint64_t,uint8_t*,size_t,uint8_t*,size_t,uint64_t,uint64_t,
                          uint64_t,uint64_t,uint64_t,uint64_t*);

static struct PlaySource *source(uint64_t io) { return (void *)(uintptr_t)io; }

bool ffplay_source_read(uint64_t io, uint8_t *dst, size_t size, uint64_t *count) {
    struct PlaySource *s=source(io);
    ssize_t n=play_read(s->file,dst,size,!s->seekable);
    if (n<0) return false;
    *count=(size_t)n;
    return true;
}

static bool transfer(struct PlaySource *s, FILE *out, uint64_t size) {
    if (!out && s->seekable && size<=INT64_MAX && !fseeko(s->file,(off_t)size,SEEK_CUR)) return true;
    uint8_t bytes[8192];
    while (size) {
        size_t n=size<sizeof bytes ? (size_t)size : sizeof bytes;
        if (play_read(s->file,bytes,n,!s->seekable)!=(ssize_t)n || (out && fwrite(bytes,1,n,out)!=n)) return false;
        size-=n;
    }
    return true;
}

bool ffplay_source_skip(uint64_t io, uint64_t count) { return transfer(source(io),NULL,count); }

bool ffplay_source_save(uint64_t io, uint64_t count) {
    struct PlaySource *s=source(io);
    s->saved=tmpfile();
    return s->saved && transfer(s,s->saved,count);
}

bool ffplay_source_rewind_saved(uint64_t io) {
    return !fseeko(source(io)->saved,0,SEEK_SET);
}

bool ffplay_source_close_saved(uint64_t io) {
    struct PlaySource *s=source(io);
    fclose(s->saved); s->saved=NULL;
    return true;
}

bool ffplay_source_position(uint64_t io, uint64_t *position) {
    *position=(uint64_t)ftello(source(io)->file);
    return true;
}

bool ffplay_source_set_position(uint64_t io, uint64_t position) {
    return !fseeko(source(io)->file,(off_t)position,SEEK_SET);
}

bool ffplay_source_flac_open(uint64_t io, uint64_t *channels, uint64_t *rate, uint64_t *bits) {
    struct PlaySource *s=source(io);
    if (!flac_reader_open(&s->flac,s->file)) return false;
    *channels=s->flac.channels; *rate=s->flac.rate; *bits=s->flac.bps;
    return true;
}

bool ffplay_source_flac_frame(uint64_t io, uint64_t *bytes) {
    struct PlaySource *s=source(io);
    size_t count;
    if (!flac_reader_frame(&s->flac,&s->decoded,&count)) return false;
    *bytes=count;
    return true;
}

static bool reserve(uint8_t **buffer, size_t *capacity, size_t size) {
    if (size<=*capacity) return true;
    uint8_t *p=realloc(*buffer,size);
    if (!p) return false;
    *buffer=p; *capacity=size;
    return true;
}

bool ffplay_source_pcm_read(uint64_t io, uint64_t replay, uint64_t wanted, uint64_t *bytes) {
    struct PlaySource *s=source(io);
    if (!reserve(&s->wire,&s->wire_cap,(size_t)wanted)) return false;
    ssize_t n=play_read(replay?s->saved:s->file,s->wire,(size_t)wanted,!s->seekable && !replay);
    if (n<0) return false;
    s->decoded=s->wire; *bytes=(size_t)n;
    return true;
}

bool ffplay_source_convert(uint64_t io, uint64_t bytes, uint64_t bits, uint64_t size, uint64_t *written) {
    struct PlaySource *s=source(io);
    if (!reserve(&s->pcm,&s->pcm_cap,(size_t)size) ||
        !vive_wav_pcm_convert(s->decoded,(size_t)bytes,s->pcm,s->pcm_cap,bits,16,written)) return false;
    s->decoded=s->pcm;
    return true;
}

bool vive_ffplay_input_select(const uint8_t*,size_t,uint64_t,uint64_t,uint64_t,uint64_t*);

bool play_select(FILE *input,uint64_t forced,uint64_t last,uint64_t flags,uint64_t *format) {
    uint8_t prefix[9];
    ssize_t n=forced?0:pread(fileno(input),prefix,sizeof prefix,0);
    return vive_ffplay_input_select(prefix,n>0?(size_t)n:0,forced,last,flags,format);
}

bool play_source_open(struct PlaySource *s, FILE *input, uint64_t format) {
    struct stat st;
    *s=(struct PlaySource){.file=input};
    if (fstat(fileno(input),&st) || setvbuf(input,NULL,_IONBF,0)) return false;
    s->seekable=S_ISREG(st.st_mode);
    if (!format && !play_select(input,format,PLAY_FORMAT_FLAC,0,&format)) return false;
    uint64_t flac;
    if (!vive_ffplay_input_open((uintptr_t)s,s->state,sizeof s->state,s->header,sizeof s->header,
                                s->seekable,format,&flac,&s->channels,&s->rate)) return false;
    s->compressed=flac!=0;
    return true;
}

bool play_source_packet(struct PlaySource *s, uint64_t packet_frames, const uint8_t **pcm,
                        size_t *bytes, uint64_t *first) {
    uint64_t offset, count, next;
    if (!vive_ffplay_input_packet((uintptr_t)s,s->state,sizeof s->state,s->header,sizeof s->header,
                                  s->seekable,s->compressed,s->frame,packet_frames,&offset,&count,&next)) return false;
    *first=s->frame; s->frame=next;
    *bytes=(size_t)count; *pcm=count?s->decoded+offset:NULL;
    return true;
}

bool play_source_seek(struct PlaySource *s, uint64_t target, uint64_t packet_frames) {
    uint64_t next;
    if (!vive_ffplay_input_seek((uintptr_t)s,s->state,sizeof s->state,s->header,sizeof s->header,
                                s->seekable,s->compressed,s->frame,packet_frames,target,&next)) return false;
    s->frame=next;
    return true;
}

void play_source_close(struct PlaySource *s) {
    free(s->wire); free(s->pcm);
    if (s->saved) fclose(s->saved);
    flac_reader_close(&s->flac);
}
