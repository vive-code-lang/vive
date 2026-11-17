/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "io_abi.h"

static AVFormatContext *fio_context(uint64_t context)
{
    return (AVFormatContext *)(uintptr_t)context;
}

static char **fio_list(uint64_t context, uint64_t index)
{
    static const size_t offsets[] = {
        offsetof(AVFormatContext, codec_whitelist),    offsetof(AVFormatContext, format_whitelist),
        offsetof(AVFormatContext, protocol_whitelist), offsetof(AVFormatContext, protocol_blacklist),
    };
    return (char **)((uint8_t *)fio_context(context) + offsets[index]);
}

bool ff_vive_fio_list_at(uint64_t context, uint64_t index, uint64_t *text)
{
    *text = (uintptr_t)*fio_list(context, index);
    return true;
}

bool ff_vive_fio_store_list(uint64_t context, uint64_t index, uint64_t text)
{
    *fio_list(context, index) = (char *)(uintptr_t)text;
    return true;
}

bool ff_vive_fio_duplicate(uint64_t text, uint64_t *copy)
{
    *copy = (uintptr_t)av_strdup((const char *)(uintptr_t)text);
    return true;
}

bool ff_vive_fio_copy_error(uint64_t context)
{
    av_log(fio_context(context), AV_LOG_ERROR, "Failed to duplicate black/whitelist\n");
    return true;
}

bool ff_vive_fio_decompose(uint64_t url, uint64_t *status, uint64_t *span)
{
    URLComponents parts;
    int ret = ff_url_decompose(&parts, (const char *)(uintptr_t)url, NULL);
    *status = ret;
    *span = ret < 0 ? 0 : parts.url_component_end_scheme - parts.scheme;
    return true;
}

bool ff_vive_fio_write_scheme(uint64_t scheme, uint64_t url, uint64_t length)
{
    char *out = (char *)(uintptr_t)scheme;
    memcpy(out, (const char *)(uintptr_t)url, length);
    out[length] = 0;
    return true;
}

bool ff_vive_fio_matches(uint64_t scheme, uint64_t list, uint64_t *yes)
{
    *yes = av_match_list((const char *)(uintptr_t)scheme, (const char *)(uintptr_t)list, ',');
    return true;
}

bool ff_vive_fio_rejected(uint64_t context, uint64_t scheme, uint64_t field)
{
    AVFormatContext *s = fio_context(context);
    const char *name = (const char *)(uintptr_t)scheme;
    if (field == 2)
        av_log(s, AV_LOG_ERROR, "Protocol '%s' not on whitelist '%s'!\n", name, s->protocol_whitelist);
    else
        av_log(s, AV_LOG_ERROR, "Protocol '%s' on blacklist '%s'!\n", name, s->protocol_blacklist);
    return true;
}

bool ff_vive_fio_release_url(uint64_t context)
{
    av_freep(&fio_context(context)->url);
    return true;
}

bool ff_vive_fio_take_url(uint64_t context, uint64_t url)
{
    fio_context(context)->url = (char *)(uintptr_t)url;
    return true;
}

bool ff_vive_fio_close_io(uint64_t context, uint64_t io, uint64_t *status)
{
    AVFormatContext *s = fio_context(context);
    *status = s->io_close2(s, (AVIOContext *)(uintptr_t)io);
    return true;
}

bool ff_vive_fio_clear_io(uint64_t slot)
{
    *(AVIOContext **)(uintptr_t)slot = NULL;
    return true;
}

int ff_copy_whiteblacklists(AVFormatContext *dst, const AVFormatContext *src)
{
    uint64_t result;
    av_assert0(!dst->codec_whitelist && !dst->format_whitelist &&
               !dst->protocol_whitelist && !dst->protocol_blacklist);
    return vive_format_io_copy_lists((uintptr_t)dst, (uintptr_t)src, AVERROR(ENOMEM), &result)
           ? (int)result : AVERROR_INVALIDDATA;
}

int ff_is_intra_only(enum AVCodecID id)
{
    const AVCodecDescriptor *d = avcodec_descriptor_get(id);
    uint64_t yes = 0;
    vive_format_io_intra_only(!!d, d ? d->type : AVMEDIA_TYPE_UNKNOWN, d ? d->props : 0, &yes);
    return (int)yes;
}

void ff_format_set_url(AVFormatContext *s, char *url)
{
    av_assert0(url);
    vive_format_io_set_url((uintptr_t)s, (uintptr_t)url);
}

int ff_format_check_set_url(AVFormatContext *s, const char *url)
{
    char scheme[64];
    uint64_t result;
    av_assert0(url);
    return vive_format_io_check_url((uintptr_t)s, (uintptr_t)url, (uintptr_t)scheme, sizeof(scheme),
                                    AVERROR(EINVAL), AVERROR(ENOMEM), &result)
           ? (int)result : AVERROR_INVALIDDATA;
}

int ff_format_io_close(AVFormatContext *s, AVIOContext **pb)
{
    uint64_t result;
    return vive_format_io_close((uintptr_t)s, (uintptr_t)pb, (uintptr_t)*pb, &result)
           ? (int)result : AVERROR_INVALIDDATA;
}
