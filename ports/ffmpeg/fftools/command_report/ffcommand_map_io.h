/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ffmpeg_command_report.h"

bool ffmap_header(uint64_t *graphs, uint64_t *unknown, uint64_t *native)
{
    av_log(NULL, AV_LOG_INFO, "Stream mapping:\n");
    *graphs = nb_filtergraphs;
    *unknown = (uintptr_t)"?";
    *native = (uintptr_t)"native";
    return true;
}

bool ffmap_next_input(uint64_t prev, uint64_t *stream)
{
    *stream = (uintptr_t)ist_iter((InputStream *)(uintptr_t)prev);
    return true;
}

bool ffmap_input_fields(uint64_t stream, uint64_t *count, uint64_t *decoder)
{
    InputStream *ist = (InputStream *)(uintptr_t)stream;
    *count = ist->nb_filters;
    *decoder = (uintptr_t)ist->dec;
    return true;
}

bool ffmap_input_filter(uint64_t stream, uint64_t i, uint64_t *filter, uint64_t *graph)
{
    InputFilter *f = ((InputStream *)(uintptr_t)stream)->filters[i];
    *filter = (uintptr_t)f;
    *graph = (uintptr_t)f->graph;
    return true;
}

bool ffmap_simple(uint64_t graph, uint64_t *simple)
{
    *simple = !!filtergraph_is_simple((FilterGraph *)(uintptr_t)graph);
    return true;
}

bool ffmap_codec_name(uint64_t codec, uint64_t *text)
{
    *text = (uintptr_t)((const AVCodec *)(uintptr_t)codec)->name;
    return true;
}

bool ffmap_descriptor(uint64_t codec, uint64_t *text)
{
    const AVCodecDescriptor *desc = avcodec_descriptor_get(((const AVCodec *)(uintptr_t)codec)->id);
    *text = desc ? (uintptr_t)desc->name : 0;
    return true;
}

bool ffmap_same(uint64_t a, uint64_t b, uint64_t *equal)
{
    *equal = !strcmp((const char *)(uintptr_t)a, (const char *)(uintptr_t)b);
    return true;
}

bool ffmap_input(uint64_t stream, uint64_t filter, uint64_t codec)
{
    InputStream *ist = (InputStream *)(uintptr_t)stream;
    av_log(NULL, AV_LOG_INFO, "  Stream #%d:%d (%s) -> %s",
           ist->file->index, ist->index, (const char *)(uintptr_t)codec,
           ((InputFilter *)(uintptr_t)filter)->name);
    return true;
}

bool ffmap_graph(uint64_t graph)
{
    av_log(NULL, AV_LOG_INFO, " (graph %d)", ((FilterGraph *)(uintptr_t)graph)->index);
    return true;
}

bool ffmap_end_line(void)
{
    av_log(NULL, AV_LOG_INFO, "\n");
    return true;
}

bool ffmap_next_output(uint64_t prev, uint64_t *stream)
{
    *stream = (uintptr_t)ost_iter((OutputStream *)(uintptr_t)prev);
    return true;
}

bool ffmap_output_fields(uint64_t stream, uint64_t *attachment, uint64_t *filter)
{
    OutputStream *ost = (OutputStream *)(uintptr_t)stream;
    *attachment = (uintptr_t)ost->attachment_filename;
    *filter = (uintptr_t)ost->filter;
    return true;
}

bool ffmap_output_graph(uint64_t filter, uint64_t *graph)
{
    *graph = (uintptr_t)((OutputFilter *)(uintptr_t)filter)->graph;
    return true;
}

bool ffmap_attachment(uint64_t stream, uint64_t attachment)
{
    OutputStream *ost = (OutputStream *)(uintptr_t)stream;
    av_log(NULL, AV_LOG_INFO, "  File %s -> Stream #%d:%d\n",
           (const char *)(uintptr_t)attachment, ost->file->index, ost->index);
    return true;
}

bool ffmap_filter(uint64_t filter)
{
    av_log(NULL, AV_LOG_INFO, "  %s", ((OutputFilter *)(uintptr_t)filter)->name);
    return true;
}

bool ffmap_encoder(uint64_t stream)
{
    OutputStream *ost = (OutputStream *)(uintptr_t)stream;
    av_log(NULL, AV_LOG_INFO, " -> Stream #%d:%d (%s)\n", ost->file->index,
           ost->index, ost->enc->enc_ctx->codec->name);
    return true;
}

bool ffmap_stream(uint64_t stream)
{
    OutputStream *ost = (OutputStream *)(uintptr_t)stream;
    av_log(NULL, AV_LOG_INFO, "  Stream #%d:%d -> #%d:%d",
           ost->ist->file->index, ost->ist->index, ost->file->index, ost->index);
    return true;
}

bool ffmap_has_encoder(uint64_t stream, uint64_t *present)
{
    *present = !!((OutputStream *)(uintptr_t)stream)->enc;
    return true;
}

bool ffmap_codecs(uint64_t stream, uint64_t *decoder, uint64_t *encoder)
{
    OutputStream *ost = (OutputStream *)(uintptr_t)stream;
    *decoder = (uintptr_t)ost->ist->dec;
    *encoder = (uintptr_t)ost->enc->enc_ctx->codec;
    return true;
}

bool ffmap_names(uint64_t input, uint64_t decoder, uint64_t output, uint64_t encoder)
{
    av_log(NULL, AV_LOG_INFO, " (%s (%s) -> %s (%s))",
           (const char *)(uintptr_t)input, (const char *)(uintptr_t)decoder,
           (const char *)(uintptr_t)output, (const char *)(uintptr_t)encoder);
    return true;
}

bool ffmap_copy(void)
{
    av_log(NULL, AV_LOG_INFO, " (copy)");
    return true;
}
