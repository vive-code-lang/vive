/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FORMAT_REGISTRY_BRIDGE_H
#define VIVE_FORMAT_REGISTRY_BRIDGE_H
#include <vive_format_registry.h>
#include "libavutil/avassert.h"
#define REG_WORD(p) ((uint64_t)(uintptr_t)(p))
#define REG_PTR(type, value) ((type *)(uintptr_t)(value))

typedef struct ViveFormatProbe {
    AVIOContext *io;
    const AVInputFormat **found;
    void *logctx;
    AVProbeData data;
    uint8_t *storage;
} ViveFormatProbe;

bool ff_vive_registry_output(uint64_t cursor, uint64_t *next, uint64_t *format,
                             uint64_t *experimental, uint64_t *name, uint64_t *mime, uint64_t *extensions)
{
    void *index = REG_PTR(void, cursor);
    const AVOutputFormat *f = av_muxer_iterate(&index);
    *next = REG_WORD(index);
    *format = REG_WORD(f);
    *experimental = f && (f->flags & AVFMT_EXPERIMENTAL);
    *name = REG_WORD(f ? f->name : NULL);
    *mime = REG_WORD(f ? f->mime_type : NULL);
    *extensions = REG_WORD(f ? f->extensions : NULL);
    return true;
}

bool ff_vive_registry_input(uint64_t cursor, uint64_t *next, uint64_t *format, uint64_t *name)
{
    void *index = REG_PTR(void, cursor);
    const AVInputFormat *f = av_demuxer_iterate(&index);
    *next = REG_WORD(index);
    *format = REG_WORD(f);
    *name = REG_WORD(f ? f->name : NULL);
    return true;
}

bool ff_vive_registry_match_name(uint64_t text, uint64_t names, uint64_t *found)
{
    *found = av_match_name(REG_PTR(const char, text), REG_PTR(const char, names)) != 0;
    return true;
}

bool ff_vive_registry_equal(uint64_t a, uint64_t b, uint64_t *equal)
{
    *equal = !strcmp(REG_PTR(const char, a), REG_PTR(const char, b));
    return true;
}

bool ff_vive_registry_extension(uint64_t filename, uint64_t extensions, uint64_t *found)
{
    *found = av_match_ext(REG_PTR(const char, filename), REG_PTR(const char, extensions)) != 0;
    return true;
}

bool ff_vive_registry_sequence(uint64_t filename, uint64_t *yes)
{
#if CONFIG_IMAGE2_MUXER
    const char *file = REG_PTR(const char, filename);
    *yes = av_filename_number_test(file) && ff_guess_image2_codec(file) != AV_CODEC_ID_NONE;
#else
    *yes = 0;
#endif
    return true;
}

bool ff_vive_registry_profile(uint64_t raw, uint64_t *experimental, uint64_t *nofile,
                              uint64_t *image, uint64_t *probe, uint64_t *extensions, uint64_t *mime)
{
    const AVInputFormat *f = REG_PTR(const AVInputFormat, raw);
    *experimental = !!(f->flags & AVFMT_EXPERIMENTAL);
    *nofile = !!(f->flags & AVFMT_NOFILE);
    *image = !strcmp(f->name, "image2");
    *probe = !!ffifmt(f)->read_probe;
    *extensions = REG_WORD(f->extensions);
    *mime = REG_WORD(f->mime_type);
    return true;
}

bool ff_vive_registry_probe(uint64_t job, uint64_t raw, uint64_t at, uint64_t size, uint64_t *result)
{
    const AVInputFormat *f = REG_PTR(const AVInputFormat, raw);
    AVProbeData d = *REG_PTR(const AVProbeData, job);
    d.buf += at;
    d.buf_size = size;
    int score = ffifmt(f)->read_probe(&d);
    if (score) av_log(NULL, AV_LOG_TRACE, "Probing %s score:%d size:%d\n", f->name, score, d.buf_size);
    *result = (int64_t)score;
    return true;
}

bool ff_vive_registry_mime_log(uint64_t raw, uint64_t before, uint64_t after)
{
    av_log(NULL, AV_LOG_DEBUG, "Probing %s score:%d increased to %d due to MIME type\n",
           REG_PTR(const AVInputFormat, raw)->name, (int)before, (int)after);
    return true;
}

bool ff_vive_registry_codec_fields(uint64_t raw, uint64_t *name, uint64_t *video, uint64_t *audio, uint64_t *subtitle)
{
    const AVOutputFormat *f = REG_PTR(const AVOutputFormat, raw);
    *name = REG_WORD(f->name);
    *video = f->video_codec;
    *audio = f->audio_codec;
    *subtitle = f->subtitle_codec;
    return true;
}

bool ff_vive_registry_image_codec(uint64_t file, uint64_t *codec)
{
#if CONFIG_IMAGE2_MUXER || CONFIG_IMAGE2PIPE_MUXER
    *codec = ff_guess_image2_codec(REG_PTR(const char, file));
#else
    *codec = AV_CODEC_ID_NONE;
#endif
    return true;
}

bool ff_vive_registry_fetch_mime(uint64_t raw)
{
    ViveFormatProbe *p = REG_PTR(ViveFormatProbe, raw);
    if (p->io->av_class) {
        uint8_t *mime = NULL;
        av_opt_get(p->io, "mime_type", AV_OPT_SEARCH_CHILDREN, &mime);
        p->data.mime_type = (const char *)mime;
        if (mime) {
            char *semi = strchr((char *)mime, ';');
            if (semi) *semi = 0;
        }
    }
    return true;
}

bool ff_vive_registry_small_probe(uint64_t raw, uint64_t size, uint64_t minimum)
{
    av_log(REG_PTR(ViveFormatProbe, raw)->logctx, AV_LOG_ERROR,
           "Specified probe size value %u cannot be < %u\n", (unsigned)size, (unsigned)minimum);
    return true;
}

bool ff_vive_registry_reserve(uint64_t raw, uint64_t bytes, uint64_t *status)
{
    *status = (int64_t)av_reallocp(&REG_PTR(ViveFormatProbe, raw)->storage, bytes);
    return true;
}

bool ff_vive_registry_read(uint64_t raw, uint64_t at, uint64_t bytes, uint64_t *status)
{
    ViveFormatProbe *p = REG_PTR(ViveFormatProbe, raw);
    *status = (int64_t)avio_read(p->io, p->storage + at, bytes);
    return true;
}

bool ff_vive_registry_detect(uint64_t raw, uint64_t offset, uint64_t count, uint64_t threshold,
                             uint64_t *found, uint64_t *actual)
{
    ViveFormatProbe *p = REG_PTR(ViveFormatProbe, raw);
    p->data.buf = p->storage + offset;
    p->data.buf_size = count;
    memset(p->data.buf + count, 0, AVPROBE_PADDING_SIZE);
    int score = threshold;
    *p->found = av_probe_input_format2(&p->data, 1, &score);
    *found = REG_WORD(*p->found);
    *actual = score;
    return true;
}

bool ff_vive_registry_announce(uint64_t raw, uint64_t size, uint64_t score)
{
    ViveFormatProbe *p = REG_PTR(ViveFormatProbe, raw);
    if (score <= AVPROBE_SCORE_RETRY)
        av_log(p->logctx, AV_LOG_WARNING, "Format %s detected only with low score of %d, misdetection possible!\n", (*p->found)->name, (int)score);
    else
        av_log(p->logctx, AV_LOG_DEBUG, "Format %s probed with size=%d and score=%d\n", (*p->found)->name, (int)size, (int)score);
    return true;
}

bool ff_vive_registry_rewind(uint64_t raw, uint64_t count, uint64_t *status)
{
    ViveFormatProbe *p = REG_PTR(ViveFormatProbe, raw);
    *status = (int64_t)ffio_rewind_with_probe_data(p->io, &p->storage, count);
    return true;
}

bool ff_vive_registry_release_mime(uint64_t raw)
{
    av_freep(&REG_PTR(ViveFormatProbe, raw)->data.mime_type);
    return true;
}
#endif
