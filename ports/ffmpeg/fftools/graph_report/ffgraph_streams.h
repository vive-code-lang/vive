/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ffmpeg_graph_report.h"

#define FFGS(type, handle) ((type *)(uintptr_t)(handle))

bool ffgs_file(uint64_t files, uint64_t output, uint64_t index, uint64_t *file,
               uint64_t *count, uint64_t *file_index)
{
    if (output) {
        OutputFile *f = FFGS(OutputFile *, files)[index];
        *file = (uintptr_t)f;
        *count = f->nb_streams;
        *file_index = f->index;
    } else {
        InputFile *f = FFGS(InputFile *, files)[index];
        *file = (uintptr_t)f;
        *count = f->nb_streams;
        *file_index = f->index;
    }
    return true;
}

bool ffgs_format(uint64_t file, uint64_t output, uint64_t *context, uint64_t *format, uint64_t *url)
{
    if (output) {
        Muxer *m = FFGS(Muxer, file);
        *context = (uintptr_t)m->fc;
        *format = m->fc ? (uintptr_t)m->fc->oformat->name : 0;
        *url = (uintptr_t)m->of.url;
    } else {
        AVFormatContext *fc = FFGS(InputFile, file)->ctx;
        *context = (uintptr_t)fc;
        *format = fc ? (uintptr_t)fc->iformat->name : 0;
        *url = fc ? (uintptr_t)fc->url : 0;
    }
    return true;
}

bool ffgs_stream(uint64_t file, uint64_t output, uint64_t index, uint64_t *stream)
{
    *stream = output ? (uintptr_t)FFGS(OutputFile, file)->streams[index]
                     : (uintptr_t)FFGS(InputFile, file)->streams[index];
    return true;
}

bool ffgs_stream_info(uint64_t stream, uint64_t output, uint64_t *parameters, uint64_t *media,
                      uint64_t *index, uint64_t *codec, uint64_t *actor)
{
    if (output) {
        OutputStream *ost = FFGS(OutputStream, stream);
        *parameters = ost->st ? (uintptr_t)ost->st->codecpar : 0;
        *media = ost->type;
        *index = ost->index;
        *codec = 0;
        *actor = (uintptr_t)ost->enc;
    } else {
        InputStream *ist = FFGS(InputStream, stream);
        *parameters = (uintptr_t)ist->par;
        *media = ist->par ? ist->par->codec_type : AVMEDIA_TYPE_UNKNOWN;
        *index = ist->index;
        *codec = (uintptr_t)ist->dec;
        *actor = (uintptr_t)ist->decoder;
    }
    return true;
}

bool ffgs_description(uint64_t parameters, uint64_t *named, uint64_t *name)
{
    const AVCodecDescriptor *d = avcodec_descriptor_get(FFGS(AVCodecParameters, parameters)->codec_id);
    *named = d && d->name;
    *name = d ? (uintptr_t)d->long_name : 0;
    return true;
}

bool ffgs_decoder_name(uint64_t codec, uint64_t *name)
{
    *name = (uintptr_t)FFGS(const AVCodec, codec)->name;
    return true;
}

bool ffgs_encoder_name(uint64_t encoder, uint64_t *name)
{
    AVCodecContext *ctx = FFGS(Encoder, encoder)->enc_ctx;
    *name = (uintptr_t)ctx->av_class->item_name(ctx);
    return true;
}

bool ffgs_source(uint64_t stream, uint64_t *source, uint64_t *filtered)
{
    OutputStream *ost = FFGS(OutputStream, stream);
    *source = (uintptr_t)ost->ist;
    *filtered = !!ost->filter;
    return true;
}

bool ffgs_source_index(uint64_t source, uint64_t *file, uint64_t *index)
{
    InputStream *ist = FFGS(InputStream, source);
    *file = ist->file->index;
    *index = ist->index;
    return true;
}

bool ffgs_byte(uint64_t string, uint64_t index, uint64_t *value)
{
    *value = FFGS(const unsigned char, string)[index];
    return true;
}

bool ffgs_duplicate(uint64_t string, uint64_t start, uint64_t size, uint64_t *text)
{
    *text = (uintptr_t)av_strndup(FFGS(const char, string) + start, size);
    return true;
}

bool ffgs_release(uint64_t text)
{
    av_free(FFGS(void, text));
    return true;
}

/* A graph node is an input stream, output stream, decoder or encoder. */
static const char *const ffgs_node_id[] = { "r_in_%d_%d", "r_out__%d_%d", "in_%d_%d", "out__%d_%d" };

bool ffgs_group(uint64_t g, uint64_t kind)
{
    GraphPrintContext *gpc = FFGS(GraphPrintContext, g);
    static const struct { SectionID id; const char *name; } groups[] = {
        { SECTION_ID_INPUTFILES, "Inputs" }, { SECTION_ID_OUTPUTFILES, "Outputs" },
        { SECTION_ID_DECODERS, "Decoders" }, { SECTION_ID_ENCODERS, "Encoders" }
    };
    if (kind == 4)
        avtext_print_section_header(gpc->tfc, NULL, SECTION_ID_STREAMLINKS);
    else
        print_section_header_id(gpc, groups[kind].id, groups[kind].name, 0);
    return true;
}

static void ffgs_section(uint64_t g, SectionID section, char *id, const char *type, unsigned flags)
{
    AVTextFormatSectionContext ctx = { .context_id = id, .context_type = type, .context_flags = flags };
    avtext_print_section_header(FFGS(GraphPrintContext, g)->tfc, &ctx, section);
    av_free(id);
}

bool ffgs_file_header(uint64_t g, uint64_t output, uint64_t index)
{
    ffgs_section(g, output ? SECTION_ID_OUTPUTFILE : SECTION_ID_INPUTFILE,
                 av_asprintf(output ? "Output_%d" : "Input_%d", (int)index), NULL, 0);
    return true;
}

bool ffgs_streams_header(uint64_t g, uint64_t output, uint64_t index)
{
    ffgs_section(g, output ? SECTION_ID_OUTPUTSTREAMS : SECTION_ID_INPUTSTREAMS,
                 av_asprintf(output ? "OutputStreams_%d" : "InputStreams_%d", (int)index), NULL, 0);
    return true;
}

bool ffgs_node_header(uint64_t g, uint64_t kind, uint64_t file, uint64_t index,
                      uint64_t media, uint64_t flags)
{
    static const SectionID sections_for_node[] = {
        SECTION_ID_INPUTSTREAM, SECTION_ID_OUTPUTSTREAM, SECTION_ID_DECODER, SECTION_ID_ENCODER
    };
    ffgs_section(g, sections_for_node[kind], av_asprintf(ffgs_node_id[kind], (int)file, (int)index),
                 av_get_media_type_string((enum AVMediaType)media), flags);
    return true;
}

bool ffgs_link_header(uint64_t g, uint64_t media)
{
    ffgs_section(g, SECTION_ID_STREAMLINK, NULL, av_get_media_type_string((enum AVMediaType)media), 0);
    return true;
}

bool ffgs_footer(uint64_t g)
{
    avtext_print_section_footer(FFGS(GraphPrintContext, g)->tfc);
    return true;
}

bool ffgs_index(uint64_t g, uint64_t index)
{
    GraphPrintContext *gpc = FFGS(GraphPrintContext, g);
    AVTextFormatContext *tfc = gpc->tfc;
    print_fmt("index", "%d", (int)index);
    return true;
}

bool ffgs_print_format(uint64_t g, uint64_t output, uint64_t name)
{
    GraphPrintContext *gpc = FFGS(GraphPrintContext, g);
    avtext_print_string(gpc->tfc, output ? "muxer_name" : "demuxer_name", FFGS(const char, name), 0);
    return true;
}

bool ffgs_url(uint64_t g, uint64_t url)
{
    GraphPrintContext *gpc = FFGS(GraphPrintContext, g);
    avtext_print_string(gpc->tfc, "url", FFGS(const char, url), 0);
    return true;
}

bool ffgs_extension(uint64_t g, uint64_t ext)
{
    GraphPrintContext *gpc = FFGS(GraphPrintContext, g);
    avtext_print_string(gpc->tfc, "file_extension", FFGS(const char, ext), 0);
    return true;
}

bool ffgs_id(uint64_t g, uint64_t key, uint64_t kind, uint64_t file, uint64_t index)
{
    GraphPrintContext *gpc = FFGS(GraphPrintContext, g);
    AVTextFormatContext *tfc = gpc->tfc;
    static const char *const keys[] = { "id", "source_id", "dest_id", "source_stream_id", "dest_stream_id" };
    print_fmt(keys[key], ffgs_node_id[kind], (int)file, (int)index);
    return true;
}

bool ffgs_name(uint64_t g, uint64_t name)
{
    GraphPrintContext *gpc = FFGS(GraphPrintContext, g);
    AVTextFormatContext *tfc = gpc->tfc;
    print_fmt("name", "%s", FFGS(const char, name));
    return true;
}

bool ffgs_default_name(uint64_t g, uint64_t kind)
{
    static const char *const names[] = { "unknown", "Attachment", "Data", "" };
    return ffgs_name(g, (uintptr_t)names[kind]);
}

bool ffgs_media(uint64_t g, uint64_t media)
{
    GraphPrintContext *gpc = FFGS(GraphPrintContext, g);
    avtext_print_string(gpc->tfc, "media_type", av_get_media_type_string((enum AVMediaType)media), gpc->opt_flags);
    return true;
}

bool ffgs_operation(uint64_t g, uint64_t encoded)
{
    GraphPrintContext *gpc = FFGS(GraphPrintContext, g);
    avtext_print_string(gpc->tfc, "operation", encoded ? "Transcode" : "Stream Copy", 0);
    return true;
}

bool ffgs_start_caps(uint64_t g)
{
    GraphPrintContext *gpc = FFGS(GraphPrintContext, g);
    av_bprint_clear(&gpc->pbuf);
    return true;
}

bool ffgs_append_char(uint64_t g, uint64_t value)
{
    GraphPrintContext *gpc = FFGS(GraphPrintContext, g);
    av_bprint_chars(&gpc->pbuf, (char)value, 1);
    return true;
}

bool ffgs_finish_caps(uint64_t g)
{
    GraphPrintContext *gpc = FFGS(GraphPrintContext, g);
    avtext_print_string(gpc->tfc, "name", gpc->pbuf.str, 0);
    return true;
}

#undef FFGS
