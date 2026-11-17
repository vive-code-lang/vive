/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include MUX_INIT_SOURCE

static void keyframe_times(void)
{
    AVChapter a = { .start=9, .time_base={1,3} };
    AVChapter b = { .start=40, .time_base={1,100} };
    AVChapter *chapters[] = { &a, &b };
    AVFormatContext fmt = { .chapters=chapters, .nb_chapters=2 };
    Muxer mux = { .fc=&fmt };
    KeyframeForceCtx kf = {0};
    char spec[] = "2.0,chapters+0.125,0,chapters-0.25,2.0,-0.125";
    const int64_t expected[] = { -125000, 0, 150000, 525000, 2000000, 2000000, 2750000, 3125000 };
    av_assert0(!parse_forced_key_frames(NULL, &kf, &mux, spec));
    av_assert0(kf.nb_pts == FF_ARRAY_ELEMS(expected));
    for (int i = 0; i < kf.nb_pts; i++) {
        av_assert0(kf.pts[i] == expected[i]);
        printf("keyframe %d %"PRId64"\n", i, kf.pts[i]);
    }
    av_freep(&kf.pts);
    int64_t limits[] = { INT64_MAX, 0, -1, INT64_MIN, 0 };
    qsort(limits, FF_ARRAY_ELEMS(limits), sizeof(*limits), compare_int64);
    av_assert0(limits[0] == INT64_MIN && limits[1] == -1 && limits[2] == 0 &&
               limits[3] == 0 && limits[4] == INT64_MAX);
}

static void copy_parameters(enum AVCodecID id, int block, int source_rate, int output_rate,
                            int aspect, int native_timebase, int copy_start, int prior)
{
    InputFile ifile = { .start_time=180000, .ts_offset=35000 };
    InputStream ist = { .file=&ifile };
    OptionsContext options = {0};
    Muxer mux = {0};
    MuxStream stream = {0};
    AVDictionary *opts = NULL;
    AVPacketSideData *sd;
    int video = id == AV_CODEC_ID_MPEG4;
    ifile.ctx = avformat_alloc_context();
    av_assert0(ifile.ctx && !avformat_alloc_output_context2(&mux.fc, NULL, "matroska", NULL));
    ist.st = avformat_new_stream(ifile.ctx, NULL);
    stream.ost.st = avformat_new_stream(mux.fc, NULL);
    av_assert0(ist.st && stream.ost.st);
    ist.par = avcodec_parameters_alloc();
    stream.par_in = avcodec_parameters_alloc();
    av_assert0(ist.par && stream.par_in);
    ist.par->codec_type = video ? AVMEDIA_TYPE_VIDEO : AVMEDIA_TYPE_AUDIO;
    ist.par->codec_id = id;
    ist.par->block_align = block;
    ist.par->width = 16;
    ist.par->height = 8;
    ist.par->sample_aspect_ratio = (AVRational){5,3};
    ist.st->sample_aspect_ratio = (AVRational){4,3};
    ist.st->r_frame_rate = (AVRational){24000,1001};
    ist.st->avg_frame_rate = (AVRational){25,1};
    ist.st->time_base = (AVRational){6,300};
    if (source_rate)
        ist.framerate = (AVRational){source_rate,1};
    if (output_rate)
        stream.frame_rate = (AVRational){output_rate,1};
    if (aspect)
        stream.ost.frame_aspect_ratio = (AVRational){16,9};
    if (native_timebase)
        stream.ost.st->time_base = (AVRational){1,90000};
    mux.of.start_time = copy_start ? 100000 : AV_NOPTS_VALUE;
    copy_ts = copy_start;
    stream.copy_prior_start = prior;
    stream.ts_copy_start = -123;
    stream.ost.ist = &ist;
    stream.ost.file = &mux.of;
    sd = av_packet_side_data_new(&ist.st->codecpar->coded_side_data,
                                 &ist.st->codecpar->nb_coded_side_data,
                                 AV_PKT_DATA_STRINGS_METADATA, 5, 0);
    av_assert0(sd);
    memcpy(sd->data, "a\0b\0c", 5);
    av_assert0(!streamcopy_init(&options, &mux, &stream.ost, &opts));
    av_assert0(stream.ost.st->codecpar->nb_coded_side_data == 1);
    const AVPacketSideData *copy = stream.ost.st->codecpar->coded_side_data;
    av_assert0(copy->type == sd->type && copy->size == 5 && copy->data != sd->data);
    av_assert0(!memcmp(copy->data, sd->data, copy->size));
    if (video || id == AV_CODEC_ID_AC3 || (id == AV_CODEC_ID_MP3 && (block == 1 || block == 576 || block == 1152)))
        av_assert0(stream.par_in->block_align == 0);
    else
        av_assert0(stream.par_in->block_align == block);
    av_assert0(stream.ts_copy_start == (prior ? -123 : copy_start ? 215000 : 0));
    AVRational rate = stream.ost.st->avg_frame_rate, tb = stream.ost.st->time_base;
    int expected_rate = output_rate ? output_rate : source_rate ? source_rate : 25;
    av_assert0(rate.num == expected_rate && rate.den == 1);
    int expected_base = native_timebase ? 90000 : output_rate ? output_rate : source_rate ? source_rate : 50;
    av_assert0(tb.num == 1 && tb.den == expected_base);
    if (video) {
        AVRational sar = stream.ost.st->sample_aspect_ratio;
        av_assert0(sar.num == (aspect ? 8 : 4) && sar.den == (aspect ? 9 : 3));
        av_assert0(!av_cmp_q(sar, stream.par_in->sample_aspect_ratio));
        av_assert0(!av_cmp_q(ist.st->r_frame_rate, stream.ost.st->r_frame_rate));
    }
    printf("%s block=%d rate=%d/%d timebase=%d/%d start=%"PRId64" side=%zu\n",
           avcodec_get_name(id), stream.par_in->block_align, rate.num, rate.den,
           tb.num, tb.den, stream.ts_copy_start, copy->size);
    av_dict_free(&opts);
    avcodec_parameters_free(&ist.par);
    avcodec_parameters_free(&stream.par_in);
    avformat_free_context(ifile.ctx);
    avformat_free_context(mux.fc);
}

int main(void)
{
    enum AVCodecID codecs[] = { AV_CODEC_ID_MP3, AV_CODEC_ID_AC3, AV_CODEC_ID_AAC, AV_CODEC_ID_MPEG4 };
    int blocks[] = { 1, 576, 1152, 333 };
    av_log_set_level(AV_LOG_ERROR);
    keyframe_times();
    for (int c = 0; c < FF_ARRAY_ELEMS(codecs); c++)
        for (int b = 0; b < FF_ARRAY_ELEMS(blocks); b++)
            for (int mode = 0; mode < 8; mode++)
                copy_parameters(codecs[c], blocks[b], mode & 1 ? 30 : 0, mode & 2 ? 60 : 0,
                                mode & 1, mode & 4, mode & 4, mode & 2);
    return 0;
}
