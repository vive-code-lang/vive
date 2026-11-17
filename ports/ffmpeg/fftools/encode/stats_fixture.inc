/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included after the command encoder implementation for its private counters. */
static void stats_record(OutputStream *stream, AVFrame *frame, AVPacket *pkt, unsigned serial)
{
    EncStatsComponent components[2 * (ENC_STATS_KEYFRAME + 1)];
    uint8_t literal[] = { '#', 0, '|' }, *bytes;
    EncStats stats = { .components = components };
    int length;

    av_assert0(avio_open_dyn_buf(&stats.io) == 0);
    av_assert0(pthread_mutex_init(&stats.lock, NULL) == 0);
    for (int type = ENC_STATS_LITERAL; type <= ENC_STATS_KEYFRAME; type++) {
        int pre = type == ENC_STATS_SAMPLE_NUM || type == ENC_STATS_NB_SAMPLES;
        int post = type == ENC_STATS_DTS || type == ENC_STATS_DTS_TIME || type >= ENC_STATS_PKT_SIZE;
        if ((frame && post) || (!frame && pre)) continue;
        components[stats.nb_components++] = (EncStatsComponent){
            .type = type, .str = literal, .str_len = sizeof(literal)
        };
        components[stats.nb_components++] = (EncStatsComponent){
            .type = ENC_STATS_LITERAL, .str = literal + 2, .str_len = 1
        };
    }
    enc_stats_write(stream, &stats, frame, pkt, UINT64_MAX - serial);
    length = avio_close_dyn_buf(stats.io, &bytes);
    av_assert0(length > 0 && bytes[length - 1] == '\n');
    fwrite(bytes, 1, length, stdout);
    av_free(bytes);
    pthread_mutex_destroy(&stats.lock);
}

static void stats_fields(OutputStream *stream, AVFrame *frame, AVPacket *pkt)
{
    FrameData *fd;
    frame->pts = -3099;
    frame->time_base = (AVRational){ 1001, 30000 };
    frame->nb_samples = 117;
    stream->enc->samples_encoded = UINT64_MAX - 48;
    stats_record(stream, frame, NULL, 0);
    frame->opaque_ref = av_buffer_allocz(sizeof(*fd));
    av_assert0(frame->opaque_ref);
    fd = (FrameData *)frame->opaque_ref->data;
    fd->dec.pts = 7093;
    fd->dec.tb = (AVRational){ 1, 48000 };
    fd->dec.frame_num = 191;
    stats_record(stream, frame, NULL, 1);

    pkt->dts = 5;
    pkt->pts = 9;
    pkt->duration = 2;
    pkt->size = 917;
    pkt->time_base = (AVRational){ 1001, 60000 };
    pkt->flags = AV_PKT_FLAG_KEY;
    stats_record(stream, NULL, pkt, 2);
    pkt->opaque_ref = av_buffer_ref(frame->opaque_ref);
    av_assert0(pkt->opaque_ref);
    pkt->duration = 0;
    pkt->dts = -7;
    pkt->flags = 0;
    stats_record(stream, NULL, pkt, 3);
    fd->dec.pts = INT64_MAX;
    pkt->pts = AV_NOPTS_VALUE;
    pkt->dts = 0;
    pkt->duration = -2;
    stats_record(stream, NULL, pkt, 4);
}

static void vstats_fields(OutputStream *stream, AVPacket *pkt)
{
    AVCodecContext *codec = stream->enc->enc_ctx;
    char missing[] = "missing-vstats-dir/output";
    uint8_t *quality, bytes[512];
    size_t n;

    codec->width = 16;
    codec->height = 32;
    codec->time_base = (AVRational){ 1001, 30000 };
    codec->flags |= AV_CODEC_FLAG_PSNR;
    pkt->time_base = (AVRational){ 1, 9 };
    pkt->dts = -1;
    pkt->size = 303;
    vstats_filename = missing;
    av_assert0(update_video_stats(stream, pkt, 0) == 0 && !vstats_file && atomic_load(&stream->quality) == -1);
    av_assert0(update_video_stats(stream, pkt, 1) == AVERROR(ENOENT) && !vstats_file);
    vstats_file = tmpfile();
    av_assert0(vstats_file);
    vstats_version = 1;
    av_assert0(update_video_stats(stream, pkt, 1) == 0);
    quality = av_packet_new_side_data(pkt, AV_PKT_DATA_QUALITY_STATS, 16);
    av_assert0(quality);
    AV_WL32(quality, 487);
    quality[4] = AV_PICTURE_TYPE_P;
    quality[5] = 1;
    AV_WL64(quality + 8, (uint64_t)codec->width * codec->height * 65025);
    av_assert0(update_video_stats(stream, pkt, 1) == 0 && atomic_load(&stream->quality) == 487);
    vstats_version = 2;
    AV_WL32(quality, 235857831);
    AV_WL64(quality + 8, 1);
    pkt->dts = 19;
    av_assert0(update_video_stats(stream, pkt, 1) == 0);
    AV_WL64(quality + 8, 0);
    av_assert0(update_video_stats(stream, pkt, 1) == 0);
    AV_WL64(quality + 8, UINT64_MAX);
    av_assert0(update_video_stats(stream, pkt, 1) == 0);
    quality[5] = 0;
    av_assert0(update_video_stats(stream, pkt, 1) == 0);
    codec->flags &= ~AV_CODEC_FLAG_PSNR;
    quality[5] = 1;
    AV_WL32(quality, UINT32_MAX);
    ep_from_enc(stream->enc)->data_size = UINT64_MAX - 81;
    av_assert0(update_video_stats(stream, pkt, 1) == 0 && atomic_load(&stream->quality) == -1);

    rewind(vstats_file);
    while ((n = fread(bytes, 1, sizeof(bytes), vstats_file)) > 0)
        fwrite(bytes, 1, n, stdout);
    fclose(vstats_file);
    vstats_file = NULL;
    vstats_filename = NULL;
}

static void encoder_stats_fixture(int vstats)
{
    OutputFile file = { .index = 9 };
    EncoderPriv enc = { .data_size = UINT64_C(0xfedcba98765432), .packets_encoded = 37 };
    OutputStream stream = { .file = &file, .index = 3, .enc = &enc.e };
    AVFrame *frame = av_frame_alloc();
    AVPacket *pkt = av_packet_alloc();
    enc.e.enc_ctx = avcodec_alloc_context3(NULL);
    av_assert0(frame && pkt && enc.e.enc_ctx);
    if (vstats) vstats_fields(&stream, pkt);
    else        stats_fields(&stream, frame, pkt);
    av_packet_free(&pkt);
    av_frame_free(&frame);
    avcodec_free_context(&enc.e.enc_ctx);
}
