/* SPDX-License-Identifier: LGPL-2.1-or-later */
int original_command_main(int, char **);
#define main original_command_main
#include FFTOOLS_FIXTURE_UNIT
#undef main

#define expect(expr) do { if (!(expr)) { fprintf(stderr, "line %d: %s\n", __LINE__, #expr); return 1; } } while (0)

int main(void)
{
    AVFrame *frame = av_frame_alloc();
    AVPacket *packet = av_packet_alloc();
    FrameData *src = frame_data(frame);
    expect(src && src->dec.frame_num == UINT64_MAX && src->dec.pts == AV_NOPTS_VALUE);
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(src->wallclock); i++)
        expect(src->wallclock[i] == INT64_MIN);

    src->dec.pts = -991;
    src->par_enc = avcodec_parameters_alloc();
    src->par_enc->codec_id = AV_CODEC_ID_PCM_S16LE;
    AVFrameSideData *sd = av_frame_side_data_new(&src->side_data, &src->nb_side_data,
                                                 AV_FRAME_DATA_A53_CC, 3, 0);
    expect(sd);
    memcpy(sd->data, "abc", 3);
    packet->opaque_ref = av_buffer_ref(frame->opaque_ref);
    expect(packet_data_c(packet) == src && av_buffer_get_ref_count(frame->opaque_ref) == 2);

    av_max_alloc(1);
    int result = frame_data_ensure(&packet->opaque_ref, 1);
    av_max_alloc(INT_MAX);
    expect(result == AVERROR(ENOMEM) && packet_data_c(packet) == src);
    FrameData *dst = packet_data(packet);
    expect(dst && dst != src && dst->dec.pts == -991 && dst->par_enc != src->par_enc);
    expect(dst->par_enc->codec_id == AV_CODEC_ID_PCM_S16LE && dst->nb_side_data == 1);
    expect(av_buffer_get_ref_count(frame->opaque_ref) == 1);
    av_frame_free(&frame);
    expect(!memcmp(dst->side_data[0]->data, "abc", 3));
    av_packet_free(&packet);

    av_log_set_level(AV_LOG_QUIET);
    AVDictionary *opts = NULL, *used = NULL;
    av_dict_set(&opts, "g:v", "7", 0);
    expect(check_avoptions_used(opts, used, NULL, 1) == AVERROR(EINVAL));
    expect(!check_avoptions_used(opts, used, NULL, 0));
    av_dict_set(&used, "g:v", "7", 0);
    av_dict_set(&opts, "unknown-probe-option", "1", 0);
    expect(!check_avoptions_used(opts, used, NULL, 1));
    av_dict_free(&used);
    av_dict_free(&opts);

    InputFile first = { .index = 0 }, empty = { .index = 1 }, last = { .index = 2 };
    InputStream a = { .file = &first, .index = 0 }, b = { .file = &last, .index = 0 };
    InputFile *files[] = { &first, &empty, &last };
    first.streams = (InputStream *[]){ &a };
    last.streams = (InputStream *[]){ &b };
    first.nb_streams = last.nb_streams = 1;
    input_files = files;
    nb_input_files = FF_ARRAY_ELEMS(files);
    expect(ist_iter(NULL) == &a && ist_iter(&a) == &b && !ist_iter(&b));
    puts("metadata copy-on-write, allocation failure, dictionary matching and sparse iteration passed");
    return 0;
}
