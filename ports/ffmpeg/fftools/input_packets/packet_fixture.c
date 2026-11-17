/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "ffmpeg.h"
#include "libavutil/time.h"
#include "libavutil/avassert.h"

static int64_t clock_us;
static unsigned sleep_calls, last_sleep, clock_reads;
static int seek_result, seek_calls, send_result, sends, allocation, fail_allocation;
static AVCodecParserContext *parser_override;
static int fail_frame_data;
static FrameData *attach_data(AVPacket *pkt) { return fail_frame_data ? NULL : packet_data(pkt); }
static int64_t read_clock(void) { clock_reads++; return clock_us; }
static int record_sleep(unsigned delay) { sleep_calls++; last_sleep=delay; clock_us+=delay; return 0; }
static int record_seek(AVFormatContext *ctx, int index, int64_t minimum, int64_t ts, int64_t maximum, int flags)
{
    av_assert0(index == -1 && minimum == INT64_MIN && ts == ctx->start_time && ts == maximum && !flags);
    seek_calls++; return seek_result;
}
static int send_packet(Scheduler *sch, unsigned file, AVPacket *pkt, unsigned flags)
{
    av_assert0(!sch && file == 2 && pkt->stream_index == 7 && flags == 23);
    sends++; return send_result;
}
static AVPacket *allocate_packet(void)
{
    allocation++;
    return allocation == fail_allocation ? NULL : av_packet_alloc();
}
static AVCodecParserContext *get_parser(const AVStream *st) { return parser_override; }

#define packet_data attach_data
#define av_gettime_relative read_clock
#define av_usleep record_sleep
#define avformat_seek_file record_seek
#define sch_demux_send send_packet
#define av_packet_alloc allocate_packet
#define av_stream_get_parser get_parser
#include TARGET_DEMUX_SOURCE
#undef av_stream_get_parser
#undef av_packet_alloc
#undef sch_demux_send
#undef avformat_seek_file
#undef av_usleep
#undef av_gettime_relative
#undef packet_data

typedef struct Job {
    Demuxer d;
    DemuxStream streams[3];
    InputStream *table[3];
} Job;

static void init_job(Job *job, int n)
{
    memset(job, 0, sizeof(*job));
    Demuxer *d = &job->d;
    d->f.ctx = avformat_alloc_context();
    d->f.ctx->iformat = av_find_input_format("yuv4mpegpipe");
    av_assert0(d->f.ctx && d->f.ctx->iformat);
    d->f.ctx->start_time = 1000;
    d->f.start_time_effective=0; d->f.start_time=AV_NOPTS_VALUE;
    d->recording_time=INT64_MAX;
    d->f.streams=job->table; d->f.nb_streams=n;
    d->min_pts=d->max_pts=(Timestamp){.ts=AV_NOPTS_VALUE,.tb={1,1000}};
    d->duration=(Timestamp){.ts=0,.tb={1,1000}};
    d->last_ts=AV_NOPTS_VALUE;
    for (int i=0; i<n; i++) {
        DemuxStream *ds=&job->streams[i];
        AVStream *st=avformat_new_stream(d->f.ctx,NULL);
        st->time_base=(AVRational){1,1000};st->pts_wrap_bits=33;
        st->codecpar->codec_type=AVMEDIA_TYPE_DATA;
        ds->ist.st=st;ds->ist.par=st->codecpar;ds->ist.file=&d->f;ds->ist.index=i;
        ds->first_dts=ds->next_dts=AV_NOPTS_VALUE;
        ds->ts_scale=1;job->table[i]=&ds->ist;
    }
}
static void free_job(Job *job) { avformat_free_context(job->d.f.ctx); }

static void dts_cases(void)
{
    Job j;init_job(&j,1);
    DemuxStream *ds=&j.streams[0];
    AVPacket *p=av_packet_alloc();
    FrameData fd={0};
    AVCodecParserContext parser={0};
    AVCodecDescriptor desc={.props=AV_CODEC_PROP_FIELDS};
    for (int media=0;media<3;media++)
        for (int mode=0;mode<128;mode++) {
            ds->ist.par->codec_type=media==0?AVMEDIA_TYPE_VIDEO:media==1?AVMEDIA_TYPE_AUDIO:AVMEDIA_TYPE_SUBTITLE;
            ds->ist.st->avg_frame_rate=(AVRational){mode&1?25:0,1};
            ds->ist.par->video_delay=2;
            ds->ist.par->frame_size=1024;ds->ist.par->sample_rate=mode&2?48000:0;
            ds->ist.framerate=(AVRational){mode&2?30000:0,1001};
            ds->ist.par->framerate=(AVRational){mode&4?25:0,1};
            ds->codec_desc=mode&8?&desc:NULL;parser.repeat_pict=mode%4;parser_override=mode&16?&parser:NULL;
            ds->saw_first_ts=!!(mode&64);ds->dts=-74000;ds->next_dts=mode&32?AV_NOPTS_VALUE:17000;
            p->pts=mode&8?AV_NOPTS_VALUE:6;p->dts=mode&4?12:AV_NOPTS_VALUE;
            p->duration=mode&16?5:0;p->time_base=(AVRational){1,1000};
            av_assert0(!ist_dts_update(ds,p,&fd) && fd.dts_est==ds->dts);
            if (media==1 && ds->ist.par->sample_rate)
                av_assert0(ds->next_dts-ds->dts==21333);
            printf("predict %d %d %"PRId64" %"PRId64" %"PRId64"\n",media,mode,ds->first_dts,ds->dts,ds->next_dts);
        }
    parser_override=NULL;av_packet_free(&p);free_job(&j);
}

static void fix_cases(void)
{
    static const int64_t ticks[]={AV_NOPTS_VALUE,-20,-1,0,1,16,17,31,32,33,1000};
    Job j;init_job(&j,1);
    Demuxer *d=&j.d;DemuxStream *ds=&j.streams[0];
    AVPacket *p=av_packet_alloc();FrameData fd={0};
    ds->ist.st->pts_wrap_bits=5;
    for (int kind=0;kind<3;kind++)
        for (int shape=0;shape<8;shape++)
            for (int k=0;k<FF_ARRAY_ELEMS(ticks);k++) {
                ds->ist.par->codec_type=kind==0?AVMEDIA_TYPE_DATA:kind==1?AVMEDIA_TYPE_AUDIO:AVMEDIA_TYPE_VIDEO;
                ds->ist.st->time_base=(AVRational){1,shape&2?90000:1000};
                ds->wrap_correction_done=shape&1;
                ds->saw_first_ts=0;ds->next_dts=AV_NOPTS_VALUE;ds->dts=0;
                ds->ts_scale=shape&4?0.5:1.0;d->have_audio_dec=shape&2;
                d->ts_offset_discont=shape&1?5000:0;d->f.ts_offset=shape&4?-3000:0;
                d->f.start_time_effective=shape&2?AV_NOPTS_VALUE:0;d->last_ts=AV_NOPTS_VALUE;
                d->min_pts=(Timestamp){.ts=shape&4?-3:AV_NOPTS_VALUE,.tb={1,100}};
                d->max_pts=(Timestamp){.ts=shape&4?4:AV_NOPTS_VALUE,.tb={1,100}};
                d->duration=(Timestamp){.ts=shape&4?2:0,.tb={1,1000}};
                p->pts=ticks[k];p->dts=ticks[(k+2)%FF_ARRAY_ELEMS(ticks)];p->duration=3;
                av_assert0(!ts_fixup(d,p,&fd));
                if (!shape && kind==0 && k==6) av_assert0(p->pts==-15 && !ds->wrap_correction_done);
                printf("fix %d %d %d %"PRId64" %"PRId64" %"PRId64" %"PRId64" %"PRId64" %d\n",
                       kind,shape,k,p->pts,p->dts,fd.dts_est,d->min_pts.ts,d->max_pts.ts,ds->wrap_correction_done);
            }
    av_packet_free(&p);free_job(&j);
}

static void process_and_loop(void)
{
    Job j;init_job(&j,1);
    Demuxer *d=&j.d;DemuxStream *ds=&j.streams[0];
    AVPacket *p=av_packet_alloc();
    av_assert0(!av_new_packet(p,5));
    p->dts=p->pts=5;p->duration=2;d->recording_time=5000;
    unsigned flags=0x4000;
    clock_us=89123;clock_reads=0;
    fail_frame_data=1;
    av_assert0(input_packet_process(d,p,&flags)==AVERROR(ENOMEM) && flags==0x4000 && !ds->nb_packets && !clock_reads);
    fail_frame_data=0;
    av_assert0(!input_packet_process(d,p,&flags));
    av_assert0(flags==(0x4000|DEMUX_SEND_STREAMCOPY_EOF) && ds->nb_packets==1 && ds->data_size==5);
    av_assert0(packet_data(p)->wallclock[LATENCY_PROBE_DEMUX]==89123 && clock_reads==1);
    printf("process %"PRId64" %u %"PRIu64" %"PRIu64"\n",packet_data(p)->dts_est,flags,ds->nb_packets,ds->data_size);
    for (int i=0;i<16;i++) {
        copy_ts=!!(i&1);start_at_zero=!!(i&2);d->f.start_time=i&4?2000:AV_NOPTS_VALUE;
        d->f.start_time_effective=i&8?3000:0;
        p->dts=p->pts=6;p->duration=1;flags=3;
        av_assert0(!input_packet_process(d,p,&flags));
        printf("limit %d %u %"PRId64"\n",i,flags,packet_data(p)->dts_est);
    }
    copy_ts=start_at_zero=0;
    for (int i=0;i<16;i++) {
        d->min_pts=(Timestamp){.ts=i&1?AV_NOPTS_VALUE:20,.tb={1,100}};
        d->max_pts=(Timestamp){.ts=i&2?AV_NOPTS_VALUE:5,.tb={1,10}};
        d->duration=(Timestamp){.ts=-42,.tb={1,30}};
        d->loop=i&4?2:-1;
        Timestamp end={.ts=i&8?AV_NOPTS_VALUE:310,.tb={1,500}};
        seek_result=i==0?AVERROR(EIO):2;int before=seek_calls;
        int code=seek_to_start(d,end);
        av_assert0(code==seek_result && seek_calls==before+1);
        if (i==0) av_assert0(d->duration.ts==-42 && d->duration.tb.den==30);
        printf("seek %d %d %d %"PRId64" %d %"PRId64"\n",i,code,d->loop,d->max_pts.ts,d->duration.tb.den,d->duration.ts);
    }
    av_packet_free(&p);free_job(&j);
}

static void rate_cases(void)
{
    static const int64_t desired_lag[]={-120000,0,1,299999,300000,300001,1000000};
    Job j;init_job(&j,3);
    Demuxer *d=&j.d;
    d->readrate=1.f;d->readrate_catchup=1.5f;d->readrate_initial_burst=0.;
    d->wallclock_start=5000000;
    for (int seed=0;seed<32;seed++)
        for (int k=0;k<FF_ARRAY_ELEMS(desired_lag);k++) {
            copy_ts=!!(seed&1);start_at_zero=!!(seed&2);
            d->f.start_time=seed&4?125000:AV_NOPTS_VALUE;
            d->f.start_time_effective=seed&8?250000:AV_NOPTS_VALUE;
            d->readrate=seed&16?1.25f:1.f;
            d->readrate_initial_burst=seed&4?0.125:0.0;
            clock_us=6000000;clock_reads=sleep_calls=last_sleep=0;
            for (int i=0;i<3;i++) {
                DemuxStream *ds=&j.streams[i];
                ds->discard=i==2;
                ds->first_dts=seed&8?12500:AV_NOPTS_VALUE;
                ds->dts=1000000-desired_lag[k]+(i?1500:0);
                ds->lag=seed&2?10000:0;ds->resume_wc=seed&2?5900000:0;ds->resume_pts=900000;
            }
            readrate_sleep(d);
            av_assert0(clock_reads==2);
            if (!seed && k==4) av_assert0(!j.streams[0].lag);
            if (!seed && k==5) av_assert0(j.streams[0].lag==300001);
            printf("pace %d %d %u %u %"PRId64" %"PRId64" %"PRId64" %"PRId64"\n",seed,k,sleep_calls,last_sleep,clock_us,
                   j.streams[0].lag,j.streams[1].lag,j.streams[1].resume_wc);
        }
    copy_ts=start_at_zero=0;
    /* Above 2^53 the lag threshold is computed using binary64 addition. */
    d->f.start_time=AV_NOPTS_VALUE;d->f.start_time_effective=0;d->f.nb_streams=1;
    d->readrate=1;d->readrate_initial_burst=0;d->wallclock_start=0;
    int64_t base=INT64_C(1)<<54;
    for (int i=-5;i<=5;i++) {
        DemuxStream *ds=&j.streams[0];clock_us=base;ds->first_dts=AV_NOPTS_VALUE;
        ds->dts=100000;ds->lag=base-400000+i;ds->resume_wc=0;
        readrate_sleep(d);printf("large-lag %d %"PRId64" %"PRId64"\n",i,ds->lag,ds->resume_wc);
    }
    free_job(&j);
}

static void send_and_resources(void)
{
    Job j;init_job(&j,3);Demuxer *d=&j.d;DemuxStream *ds=&j.streams[0];
    AVPacket *p=av_packet_alloc();d->f.index=2;ds->sch_idx_stream=7;
    d->nb_streams_used=2;
    const int replies[]={1,AVERROR_EXIT,AVERROR(EIO),AVERROR_EOF,AVERROR_EOF};
    const int expected[]={0,AVERROR_EXIT,AVERROR(EIO),0,AVERROR_EOF};
    for (int i=0;i<FF_ARRAY_ELEMS(replies);i++) {
        av_packet_unref(p);av_assert0(!av_new_packet(p,7));send_result=replies[i];
        int ret=do_send(d,ds,p,23,"fixture");
        av_assert0(ret==expected[i] && (!!p->buf)==(send_result!=AVERROR_EOF));
        printf("send %d %d %d %d\n",i,ret,d->nb_streams_finished,ds->finished);
    }
    av_assert0(sends==5);
    AVProgram *used=av_new_program(d->f.ctx,18), *unused=av_new_program(d->f.ctx,31);
    av_program_add_stream_index(d->f.ctx,18,0);av_program_add_stream_index(d->f.ctx,18,1);
    av_program_add_stream_index(d->f.ctx,31,2);
    j.streams[0].discard=j.streams[2].discard=1;
    discard_unused_programs(&d->f);
    av_assert0(used->discard==AVDISCARD_DEFAULT && unused->discard==AVDISCARD_ALL);
    for (int i=0;i<3;i++) {
        p->stream_index=i;report_new_stream(d,p);report_new_stream(d,p);
        av_assert0(d->nb_streams_warn==i+1);
    }
    for (int i=0;i<=2;i++) {
        DemuxThreadContext dt;allocation=0;fail_allocation=i;
        int ret=demux_thread_init(&dt);
        av_assert0(ret==(i?AVERROR(ENOMEM):0));
        av_assert0(!!dt.pkt_demux==(i!=1) && !!dt.pkt_bsf==(i==0));
        demux_thread_uninit(&dt);av_assert0(!dt.pkt_demux && !dt.pkt_bsf);
        printf("worker %d %d %d\n",i,ret,allocation);
    }
    av_packet_free(&p);free_job(&j);
}

int main(void)
{
    av_log_set_level(AV_LOG_ERROR);
    dts_cases();fix_cases();process_and_loop();rate_cases();send_and_resources();
    return 0;
}
