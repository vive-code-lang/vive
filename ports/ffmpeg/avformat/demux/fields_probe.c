/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included in a test copy of demux.c to exercise the original private ABI. */
static void trace_field_state(AVStream *st, const AVPacket *p)
{
    FFStream *sti = ffstream(st);
    printf(" %"PRId64" %"PRId64" %"PRId64" %d | %"PRId64" %"PRId64" %"PRId64
           " %"PRId64" %d %d %d %d %d", p->pts, p->dts, p->duration, p->flags,
           st->start_time, sti->first_dts, sti->cur_dts, sti->last_IP_pts, sti->last_IP_duration,
           sti->avctx->has_b_frames, sti->dts_ordered, sti->dts_misordered, sti->update_initial_durations_done);
    for (int i = 0; i <= MAX_REORDER_DELAY; i++)
        printf(" %"PRId64"/%"PRId64"/%d", sti->pts_buffer[i], sti->pts_reorder_error[i], sti->pts_reorder_error_count[i]);
    putchar('\n');
}

static void append_field_packet(PacketList *list, int stream, int64_t pts, int64_t dts, int64_t duration)
{
    AVPacket *p = av_packet_alloc();
    if (!p) abort();
    p->stream_index = stream; p->pts = pts; p->dts = dts; p->duration = duration;
    if (avpriv_packet_list_put(list, p, NULL, 0) < 0) abort();
    av_packet_free(&p);
}

static AVFormatContext *field_context(const FFInputFormat *format, enum AVCodecID id)
{
    AVFormatContext *s = avformat_alloc_context();
    if (!s) abort();
    s->iformat = &format->p;
    AVStream *st = avformat_new_stream(s, NULL);
    if (!st || !avformat_new_stream(s, NULL)) abort();
    FFStream *sti = ffstream(st);
    AVCodecParameters *par = st->codecpar;
    par->codec_id = id; par->codec_type = avcodec_get_type(id);
    par->sample_rate = 48000; av_channel_layout_default(&par->ch_layout, 2);
    sti->avctx->codec_id = id; sti->avctx->codec_type = par->codec_type; sti->avctx->sample_rate = 44100;
    av_channel_layout_default(&sti->avctx->ch_layout, 2);
    sti->codec_desc = avcodec_descriptor_get(id);
    st->time_base = (AVRational){1,90000}; st->pts_wrap_bits = 12;
    return s;
}

static void field_durations(void)
{
    static const enum AVCodecID ids[] = {AV_CODEC_ID_MPEG2VIDEO, AV_CODEC_ID_H264, AV_CODEC_ID_PCM_S16LE, AV_CODEC_ID_MP2, AV_CODEC_ID_BIN_DATA};
    FFInputFormat format = {.p.name="field-duration"};
    AVCodecParserContext parser = {0}; AVPacket p = {0};
    for (int id = 0; id < FF_ARRAY_ELEMS(ids); id++) {
        AVFormatContext *s = field_context(&format, ids[id]); AVStream *st = s->streams[0]; FFStream *sti = ffstream(st);
        for (int i = 0; i < 384; i++) {
            format.p.flags = (i & 1) ? AVFMT_NOTIMESTAMPS : 0;
            st->r_frame_rate = (AVRational){(i & 2) ? 24 : 0, 1}; st->avg_frame_rate = (AVRational){(i & 4) ? 30000 : 0,1001};
            sti->avctx->framerate = (AVRational){(i & 8) ? 48 : 0,1};
            st->time_base = (i & 16) ? (AVRational){1,25} : (AVRational){1,90000};
            sti->avctx_inited = !!(i & 32); parser.repeat_pict = (i >> 6) - 1; p.size = (i * 721) % 3184;
            int n, d; compute_frame_duration(s, &n, &d, st, (i & 64) ? &parser : NULL, &p);
            printf("duration %d %d %d %d %"PRId64"\n", id, i, n, d, ts_to_samples(st, (i & 1) ? -30000 - i : 43000 + i));
        }
        if (ids[id] == AV_CODEC_ID_H264) {
            for (int delay = 0; delay < 6; delay++) for (int n = 0; n < 22; n++) {
                sti->avctx->has_b_frames = delay; sti->nb_decoded_frames = n;
                printf("guessed %d %d %d\n", delay, n, has_decode_delay_been_guessed(st));
            }
        }
        avformat_free_context(s);
    }
}

static void field_histories(void)
{
    static const enum AVCodecID ids[] = {AV_CODEC_ID_MPEG2VIDEO, AV_CODEC_ID_H264, AV_CODEC_ID_HEVC,
                                         AV_CODEC_ID_VVC, AV_CODEC_ID_PCM_S16LE, AV_CODEC_ID_BIN_DATA};
    static const char *const names[] = {"mpeg", "mov,mp4,m4a,3gp,3g2,mj2", "flv"};
    for (int id = 0; id < FF_ARRAY_ELEMS(ids); id++) for (int mode = 0; mode < 12; mode++) {
        const FFInputFormat format = {.p.name=names[mode % 3]};
        AVFormatContext *s = field_context(&format, ids[id]); AVStream *st = s->streams[0]; FFStream *sti = ffstream(st);
        FormatContextInternal *fci = ff_fc_internal(s); AVCodecParserContext parser = {0};
        sti->avctx->has_b_frames = mode % 4; sti->need_parsing = mode & 1 ? AVSTREAM_PARSE_TIMESTAMPS : AVSTREAM_PARSE_NONE;
        sti->skip_samples = 1024; st->r_frame_rate = (AVRational){24000,1001};
        s->flags |= mode == 10 ? AVFMT_FLAG_IGNDTS : mode == 11 ? AVFMT_FLAG_NOFILLIN : 0;
        append_field_packet(&fci->fc.packet_buffer, 0, AV_NOPTS_VALUE, AV_NOPTS_VALUE, 0);
        append_field_packet(&fci->fc.packet_buffer, 1, RELATIVE_TS_BASE + 13, RELATIVE_TS_BASE + 13, 0);
        append_field_packet(&fci->parse_queue, 0, AV_NOPTS_VALUE, AV_NOPTS_VALUE, 0);
        append_field_packet(&fci->parse_queue, 0, RELATIVE_TS_BASE + 4, RELATIVE_TS_BASE + 4, 0);
        for (int i = 0; i < 270; i++) {
            AVPacket p = {0}; int64_t t = 24 * i; p.size = (i % 7) ? 310 : 0;
            switch (i % 13) {
            case 0: p.pts = p.dts = AV_NOPTS_VALUE; break;
            case 1: p.pts = RELATIVE_TS_BASE + t; p.dts = AV_NOPTS_VALUE; break;
            case 2: p.pts = AV_NOPTS_VALUE; p.dts = t; break;
            case 3: p.pts = p.dts = t; break;
            case 4: p.pts = p.dts = t - 61; break;
            case 5: p.pts = 12; p.dts = 4091; break;
            case 6: p.pts = t + 100; p.dts = t; break;
            case 7: p.pts = t; p.dts = AV_NOPTS_VALUE; break;
            case 8: p.pts = -5; p.dts = -201; break;
            default: p.pts = p.dts = t; break;
            }
            p.duration = i % 9 == 0 ? 0 : i % 9 == 1 ? -1 : i % 9 == 2 ? INT64_C(0x100000001) : 24;
            if (i % 7 == 0) p.flags |= AV_PKT_FLAG_DISCARD;
            parser.pict_type = i % 4 == 2 ? AV_PICTURE_TYPE_B : AV_PICTURE_TYPE_I;
            parser.offset = (i % 7) - 2; parser.repeat_pict = i % 3; sti->nb_decoded_frames = i;
            compute_pkt_fields(s, st, (mode & 2) ? NULL : &parser, &p, t + 48, t + 55);
            printf("packet %d %d %d", id, mode, i); trace_field_state(st, &p);
        }
        for (PacketListEntry *q = fci->fc.packet_buffer.head; q; q = get_next_pkt(s,st,q))
            printf("queued %d %d %d %"PRId64" %"PRId64" %"PRId64"\n", id,mode,q->pkt.stream_index,q->pkt.pts,q->pkt.dts,q->pkt.duration);
        avformat_free_context(s);
    }
}

static void field_log(void *ctx, int level, const char *format, va_list args)
{
    if (strncmp(format,"DTS ",4) && strncmp(format,"invalid dts/pts",15) &&
        strncmp(format,"IN delayed:",11) && strncmp(format,"OUTdelayed:",11)) return;
    char line[512]; vsnprintf(line, sizeof(line), format, args);
    char *pc = strstr(line," pc:");
    if (!pc) { printf("diagnostic %d %s", level, line); return; }
    char *tail = strchr(pc + 4, ' '); if (!tail) abort();
    int null = !strncmp(pc + 4,"(nil)",5) || !strncmp(pc + 4,"0x0 ",4);
    *pc = 0; printf("diagnostic %d %s pc:%s%s", level, line, null ? "null" : "parser", tail);
}

static void field_boundaries(void)
{
    FFInputFormat f = {.p.name="field-order"};
    AVFormatContext *s = field_context(&f, AV_CODEC_ID_MPEG2VIDEO);
    AVStream *st = s->streams[0]; FFStream *sti = ffstream(st);
    const int64_t stamps[] = {INT64_MIN + 1, -41, -9, 9, 0x7ffdffffffffffff, RELATIVE_TS_BASE, INT64_MAX - 1};
    AVCodecParserContext parser = {0}; parser.pict_type = AV_PICTURE_TYPE_P;
    s->debug = FF_FDEBUG_TS;
    av_log_set_callback(field_log); av_log_set_level(AV_LOG_DEBUG);
    for (int i = 0; i < FF_ARRAY_ELEMS(stamps); i++) for (int k = 0; k < 4; k++) {
        AVPacket p = {0}; int64_t ts = stamps[i]; p.pts = p.dts = ts; p.flags = AV_PKT_FLAG_DISCARD;
        p.duration = k & 1 ? INT_MAX : 43;
        sti->last_dts_for_order_check = ts + ((k & 1) ? 1 : -1);
        sti->dts_ordered = k == 0 ? 255 : 248; sti->dts_misordered = k == 1 ? 255 : 1;
        sti->avctx->has_b_frames = k & 1; sti->last_IP_duration = k & 2 ? INT_MAX : 0;
        compute_pkt_fields(s, st, (k & 2) ? &parser : NULL, &p, ts, ts + 1);
        printf("edge %d %d",i,k); trace_field_state(st,&p);
    }
    av_log_set_level(AV_LOG_QUIET); av_log_set_callback(av_log_default_callback);
    avformat_free_context(s);
}

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if (argc == 1) { field_durations(); field_histories(); field_boundaries(); return ferror(stdout); }
    for (int a = 1; a < argc; a++) {
        AVFormatContext *s = NULL; AVPacket *p = av_packet_alloc(); if (!p) abort();
        if (avformat_open_input(&s, argv[a], NULL, NULL) < 0 || avformat_find_stream_info(s, NULL) < 0) return 2;
        int ret, n = 0;
        while ((ret = av_read_frame(s, p)) == 0) {
            printf("public %s %d %d %"PRId64" %"PRId64" %"PRId64" %d %d\n",
                   s->iformat->name,n++,p->stream_index,p->pts,p->dts,p->duration,p->flags,p->size);
            av_packet_unref(p);
        }
        printf("finish %s %d %d\n", s->iformat->name, n, ret);
        av_packet_free(&p); avformat_close_input(&s);
        if (!n || ret != AVERROR_EOF) return 3;
    }
    return ferror(stdout);
}
