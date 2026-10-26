/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "probe.h"
#include "../matroska/matroska.h"
#include <errno.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>

extern bool vive_av_rescale_rnd(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
extern bool vive_probe_avc_info(const uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_probe_avc_packet(const uint8_t *,size_t,const uint8_t *,size_t,uint64_t,uint64_t,uint64_t *);
extern bool vive_probe_avc_clock(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
extern bool vive_probe_flac_info(const uint8_t *,size_t,uint64_t,uint64_t *,uint64_t *);
extern bool vive_probe_flac_samples(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
extern bool vive_probe_wave_duration(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
extern bool vive_probe_format(const uint8_t *,size_t,uint64_t *,uint64_t *);
extern bool vive_probe_wave_stream(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_probe_wave_packet(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_probe_mkv_clock(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_probe_m4v_profile(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t *,uint64_t *);
extern bool vive_probe_m4v_vol(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_probe_video_rate(uint64_t,uint64_t *,uint64_t *);
extern bool vive_probe_audio_fill(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_probe_rescale(uint64_t,uint64_t,uint64_t,uint64_t *);
typedef bool (*WaveInfo)(const uint8_t *,size_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_wav_ffmpeg_info(const uint8_t *,size_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_wav_ffmpeg_pipe_info(const uint8_t *,size_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *);

static struct Stream *add_stream(struct Probe *p)
{
    if (p->stream_count == sizeof(p->streams)/sizeof(*p->streams)) return NULL;
    struct Stream *s = &p->streams[p->stream_count++];
    s->start = s->duration = NO_TS;
    return s;
}
static bool add_packet(struct Probe *p,struct Packet packet)
{
    if (p->count == p->capacity) {
        size_t n = p->capacity ? p->capacity*2 : 64;
        if (n < p->capacity || n > SIZE_MAX/sizeof(packet)) return false;
        void *mem = realloc(p->packets,n*sizeof(packet));
        if (!mem) return false;
        p->packets = mem; p->capacity = n;
    }
    p->packets[p->count++] = packet;
    p->streams[packet.stream].packet_count++;
    return true;
}
extern bool vive_probe_aiff_header(const uint8_t *,size_t,uint64_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,
                                   uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_probe_aiff_packet(uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
static const char *read_aiff(struct Probe *p)
{
    static const enum Codec codecs[]={0,S8,S16BE,S24BE,S32BE,S16LE,U8,F32BE,F64BE};
    static const char *layouts[]={NULL,NULL,NULL,"2.1","4.0","5.0(side)","5.1(side)","6.1","8 channels (FL+FR+FC+LFE+SL+SR+BL+BR)"};
    struct Stream *s=add_stream(p);
    uint64_t codec,tag,align,layout,origin,extent,metadata_end;
    if (!vive_probe_aiff_header(p->bytes,p->size,p->pipe,&codec,&s->second,&s->first,&s->frames,&tag,&s->bits,
                                &align,&layout,&origin,&extent,&metadata_end)) return "AIFF header";
    if (!codec) { p->error_code=-EPERM; return "AIFF sound before COMM on a pipe"; }
    s->codec=codecs[codec]; s->layout_name=layouts[layout];
    uint32_t fourcc=(uint32_t)tag;
    s->tag=(fourcc<<24)|((fourcc&0xff00)<<8)|((fourcc>>8)&0xff00)|(fourcc>>24);
    if (s->codec==S24BE || s->codec==S32BE) s->raw_bits=s->bits;
    s->time_num=1; s->time_den=s->first; s->start=p->start_us=0; s->duration=(int64_t)s->frames;
    if (s->frames) {
        uint64_t us;
        if (!vive_probe_rescale(s->frames,1000000,s->first,&us)) return "AIFF duration";
        p->duration_us=(int64_t)us;
    }
    if (!probe_aiff_tags(p,metadata_end)) return "AIFF metadata";
    for (uint64_t used=0;used<extent;) {
        uint64_t n,pts,dt;
        if (!vive_probe_aiff_packet(extent,used,align,&n,&pts,&dt)) return "AIFF packet";
        if (!add_packet(p,(struct Packet){.pos=origin+used,.at=origin+used,.size=n,.pts=(int64_t)pts,
                                          .dts=(int64_t)pts,.duration=(int64_t)dt,.key=true})) return "packet allocation";
        used+=n;
    }
    return NULL;
}
static const char *read_wave(struct Probe *p)
{
    uint64_t tag,channels,rate,align,mask,origin,size,big,codec,batch,declared;
    WaveInfo info=p->pipe ? vive_wav_ffmpeg_pipe_info : vive_wav_ffmpeg_info;
    if (!info(p->bytes,p->size,&tag,&channels,&rate,&align,&mask,&origin,&size,&big)) return "WAVE header";
    if (!probe_wave_tags(p,origin,&declared)) return "WAVE metadata";
    struct Stream *s=add_stream(p);
    if (!vive_probe_wave_stream(tag,channels,rate,align,big,&codec,&s->bits,&batch)) return "WAVE codec";
    s->codec=(enum Codec)codec; s->tag=tag; s->first=rate; s->second=channels; s->mask=mask;
    s->time_num=1; s->time_den=rate;
    if (p->want_chapters && !probe_wave_chapters(p,origin,size)) return "WAVE chapters";
    uint64_t frames;
    if (!vive_probe_wave_duration(size,declared,align,channels,s->bits,p->pipe,&frames)) return "WAVE sample count";
    s->duration=(int64_t)frames;
    if (s->duration==NO_TS || !p->pipe) p->bit_rate=s->first*s->second*s->bits;
    if (s->duration!=NO_TS) {
        uint64_t us;
        if (!vive_probe_rescale(frames,1000000,rate,&us)) return "WAVE duration";
        p->duration_us=(int64_t)us;
    }
    for (uint64_t used=0; used<size;) {
        uint64_t pos,length,pts,dt;
        if (!vive_probe_wave_packet(p->bytes,p->size,origin,size,used,batch,align,&pos,&length,&pts,&dt)) return "WAVE packet";
        if (!add_packet(p,(struct Packet){.pos=pos,.at=pos,.size=length,.pts=(int64_t)pts,.dts=(int64_t)pts,.duration=(int64_t)dt,.key=true})) return "packet allocation";
        used+=length;
    }
    return NULL;
}
static bool header(void *ctx,const uint64_t h[7],const uint64_t selected[2])
{
    struct Probe *p=ctx;
    p->scale=h[3]; p->media_start=h[4]; p->tracks_cursor=h[1]; p->tracks_end=h[2]; memcpy(p->selected,selected,sizeof(p->selected));
    if (!probe_mkv_info(p,h[4])) return false;
    if (h[5]) {
        double value;
        if (h[5] == 4) {
            uint32_t bits=(uint32_t)h[6]; float f; memcpy(&f,&bits,sizeof(f)); value=f;
        } else { uint64_t bits=h[6]; memcpy(&value,&bits,sizeof(value)); }
        double us=value*p->scale*1000.0/1000000.0;
        if (!isfinite(us) || us < 0 || us >= 0x1p63) return false;
        p->duration_us=(int64_t)us;
    }
    return true;
}
static bool track(void *ctx,const uint64_t t[16])
{
    struct Probe *p=ctx;
    struct Stream *s=add_stream(p);
    if (!s) return false;
    switch (t[9]) {
    case VIVE_MKV_MPEG4: s->codec=MPEG4; break;
    case VIVE_MKV_PCM_S16LE: s->codec=S16LE; break;
    case VIVE_MKV_H264: s->codec=AVC; break;
    case VIVE_MKV_FLAC: s->codec=FLAC; break;
    default: return false;
    }
    if (t[13]) return false;  /* CodecDelay and Skip Samples are separate packet metadata. */
    s->track=t[1]; s->video=t[2]==1; s->first=t[3]; s->second=t[4];
    s->private_at=t[11]; s->private_size=t[12]; s->default_ns=t[7];
    s->bits=s->codec==S16LE ? 16 : 0; s->profile=16;
    if (s->video && !vive_probe_video_rate(s->default_ns,&s->fps_num,&s->fps_den)) return false;
    if (s->codec==MPEG4) {
        if (!vive_probe_m4v_profile(p->bytes,p->size,s->private_at,s->private_size,&s->profile,&s->level) ||
            !vive_probe_m4v_vol(p->bytes,p->size,s->private_at,s->private_size,&s->reorder,&s->sar_num,&s->sar_den)) return false;
    } else if (s->codec==AVC) {
        uint8_t *workspace=malloc(s->private_size);
        if (!workspace) return false;
        bool ok=vive_probe_avc_info(p->bytes+s->private_at,s->private_size,workspace,s->private_size,NULL,0,
                                    &s->profile,&s->constraints,&s->level,&s->nal_width,&s->raw_bits,&s->chroma,&s->reorder,&s->first,&s->second);
        free(workspace);
        if (!ok) return false;
    } else if (s->codec==FLAC) {
        s->raw_bits=t[10];
        if (!vive_probe_flac_info(p->bytes+s->private_at,s->private_size,s->second,&s->max_block,&s->mask)) return false;
    }
    if (!probe_mkv_track_fields(p,s)) return false;
    uint64_t a=p->scale,b=1000000000;
    while (b) { uint64_t r=a%b; a=b; b=r; }
    s->time_num=p->scale/a; s->time_den=1000000000/a;
    return true;
}
static bool frame(void *ctx,const uint64_t block[11],const uint64_t f[5])
{
    struct Probe *p=ctx;
    size_t i=0;
    while (i<p->stream_count && p->streams[i].track!=block[3]) i++;
    if (i==p->stream_count) return false;
    struct Stream *s=&p->streams[i];
    uint64_t picture=4,key=block[5],samples=0;
    if (s->codec==MPEG4) {
        if (!vive_mkv_m4v_picture(p->bytes,p->size,f[0],f[1],&picture)) return false;
        if (picture==2) s->reorder=1;
        else if (picture<4 && f[2]!=(uint64_t)NO_TS) s->anchors++;
        if (picture!=4) key=picture==0;
    } else if (s->codec==AVC) {
        if (!vive_probe_avc_packet(p->bytes+f[0],f[1],p->bytes+s->private_at,s->private_size,s->nal_width,key,&key)) return false;
    } else if (s->codec==FLAC) {
        if (!vive_probe_flac_samples(p->bytes+f[0],f[1],s->second,s->first,s->raw_bits,s->max_block,&samples)) return false;
    }
    if (f[2]!=(uint64_t)NO_TS && (s->start==NO_TS || s->start>(int64_t)f[2])) s->start=(int64_t)f[2];
    return add_packet(p,(struct Packet){.stream=i,.at=f[0],.size=f[1],.pts=(int64_t)f[2],
        .duration=(int64_t)f[3],.pos=block[6],.picture=picture,.key=key!=0,.samples=samples});
}
static const char *read_mkv(struct Probe *p)
{
    const struct ViveMkvVisitor visitor={header,track,frame};
    const char *error=vive_mkv_visit_all(p->bytes,p->size,&visitor,p);
    if (error) return error;
    if (p->want_chapters && !probe_mkv_chapters(p)) return "Matroska chapters";
    if (!probe_mkv_collect_tags(p)) return "Matroska metadata";
    uint64_t previous[64];
    for (size_t i=0;i<p->stream_count;i++) previous[i]=(uint64_t)NO_TS;
    for (size_t i=0;i<p->count;i++) {
        struct Packet *q=&p->packets[i]; struct Stream *s=&p->streams[q->stream];
        uint64_t dts,dt=(uint64_t)q->duration;
        if (s->codec==AVC) {
            if (!vive_probe_avc_clock(s->dts_window,sizeof(s->dts_window),!s->window_started,s->reorder,(uint64_t)q->pts,&dts)) return "AVC reorder";
            s->window_started=true;
        } else if (s->codec==FLAC) {
            dts=(uint64_t)q->pts;
            if (!dt && (p->scale>INT64_MAX/s->first ||
                !vive_av_rescale_rnd(q->samples,1000000000,s->first*p->scale,0,&dt))) return "FLAC duration";
        } else {
            uint64_t ref;
            if (!vive_probe_mkv_clock(s->video,q->picture,s->reorder,s->anchors,(uint64_t)q->pts,previous[q->stream],dt,q->size,s->first,s->second,p->scale,&dts,&dt,&ref)) return "packet timing";
            previous[q->stream]=ref;
        }
        q->dts=(int64_t)dts; q->duration=(int64_t)dt;
    }
    for (size_t i=0;i<p->stream_count;i++) {
        struct Stream *s=&p->streams[i];
        if (!s->video) {
            uint64_t initial=0,clock=(uint64_t)NO_TS; bool leading=true;
            for (size_t j=0;j<p->count;j++) if (p->packets[j].stream==i && p->packets[j].duration) {
                initial=(uint64_t)p->packets[j].duration; break;
            }
            for (size_t j=0;j<p->count;j++) if (p->packets[j].stream==i) {
                struct Packet *q=&p->packets[j]; uint64_t pts,dt;
                if (q->duration) leading=false;
                if (!vive_probe_audio_fill((uint64_t)q->pts,(uint64_t)q->duration,initial,leading,clock,&pts,&dt,&clock)) return "audio timing";
                q->pts=q->dts=(int64_t)pts; q->duration=(int64_t)dt;
            }
        }
        if (s->codec==MPEG4 && s->reorder && s->anchors<2) s->start=NO_TS;
        if (s->start==NO_TS) continue;
        uint64_t us;
        if (!vive_av_rescale_rnd((uint64_t)s->start,p->scale,1000,5,&us)) return "stream start time";
        if (p->start_us==NO_TS || (int64_t)us<p->start_us) p->start_us=(int64_t)us;
    }
    if (p->duration_us==NO_TS) {
        uint64_t rate=0;
        for (size_t i=0;i<p->stream_count;i++) {
            const struct Stream *s=&p->streams[i];
            if (s->video && s->packet_count>1) { rate=0; break; }
            rate+=s->first*s->second*s->bits;
        }
        p->bit_rate=rate;
        if (!p->pipe && rate && p->size>p->media_start) {
            for (size_t i=0;i<p->stream_count;i++) {
                struct Stream *s=&p->streams[i]; uint64_t ticks,us;
                if (rate>INT64_MAX/s->time_num) continue;
                if (!vive_probe_rescale(p->size-p->media_start,8*s->time_den,rate*s->time_num,&ticks) ||
                    !vive_probe_rescale(ticks,p->scale,1000,&us)) return "estimated duration";
                s->duration=(int64_t)ticks;
                if (us && (p->duration_us==NO_TS || p->duration_us<(int64_t)us)) p->duration_us=(int64_t)us;
            }
        }
    }
    return NULL;
}
const char *probe_media(struct Probe *p)
{
    uint64_t container;
    p->start_us=p->duration_us=NO_TS;
    if (!vive_probe_format(p->bytes,p->size,&container,&p->score)) return "unknown container";
    p->format=(enum Container)container;
    const char *error=p->format==AIFF ? read_aiff(p) : p->format==WAVE ? read_wave(p) : read_mkv(p);
    if (!error && p->chapter_count && !probe_chapter_ends(p)) return "chapter end time";
    if (!error && !p->pipe && p->duration_us>0 &&
        !vive_av_rescale_rnd(p->size,8000000,(uint64_t)p->duration_us,0,&p->bit_rate)) return "container bitrate";
    return error;
}
