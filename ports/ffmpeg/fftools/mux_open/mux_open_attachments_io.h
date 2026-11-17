/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked output setup. */

#include "mux_open_accessors.h"

VIVE_MUX_APPLY(vmo_attachments_init_i, ViveMuxOfAddAttachments, (s->i = 0))

VIVE_MUX_READ(vmo_attachments_i_below_o_nb_attachments, ViveMuxOfAddAttachments, !!(s->i < s->o->nb_attachments))

VIVE_MUX_READ(vmo_attachments_read_avio_open2, ViveMuxOfAddAttachments, (uint64_t)(s->err = avio_open2(&s->pb, s->o->attachments[s->i], AVIO_FLAG_READ, &int_cb, NULL)))

bool vmo_attachments_log_could_not_open_attachment_file(uint64_t state)
{
    ViveMuxOfAddAttachments *s = (ViveMuxOfAddAttachments *)(uintptr_t)state;
    av_log(s->mux, AV_LOG_FATAL, "Could not open attachment file %s.\n",
                       s->o->attachments[s->i]);
    return true;
}

VIVE_MUX_READ(vmo_attachments_read_err, ViveMuxOfAddAttachments, (uint64_t)(s->err))

VIVE_MUX_READ(vmo_attachments_avio_size_at_most_0, ViveMuxOfAddAttachments, !!((s->len = avio_size(s->pb)) <= 0))

bool vmo_attachments_log_could_not_get_size_of_the_attachment(uint64_t state)
{
    ViveMuxOfAddAttachments *s = (ViveMuxOfAddAttachments *)(uintptr_t)state;
    av_log(s->mux, AV_LOG_FATAL, "Could not get size of the attachment %s.\n",
                       s->o->attachments[s->i]);
    return true;
}

VIVE_MUX_READ(vmo_attachments_has_len, ViveMuxOfAddAttachments, !!(s->len))

VIVE_MUX_APPLY(vmo_attachments_set_err_len, ViveMuxOfAddAttachments, (s->err = s->len))

VIVE_MUX_APPLY(vmo_attachments_set_err_averror_invaliddata, ViveMuxOfAddAttachments, (s->err = AVERROR_INVALIDDATA))

VIVE_MUX_READ(vmo_attachments_len_above_int_max_minus_av_input_buffer_padding_size, ViveMuxOfAddAttachments, !!(s->len > INT_MAX - AV_INPUT_BUFFER_PADDING_SIZE))

bool vmo_attachments_log_attachment_too_large(uint64_t state)
{
    ViveMuxOfAddAttachments *s = (ViveMuxOfAddAttachments *)(uintptr_t)state;
    av_log(s->mux, AV_LOG_FATAL, "Attachment %s too large.\n",
                       s->o->attachments[s->i]);
    s->err = AVERROR(ERANGE);
    return true;
}

VIVE_MUX_APPLY(vmo_attachments_malloc, ViveMuxOfAddAttachments, (s->attachment = av_malloc(s->len + AV_INPUT_BUFFER_PADDING_SIZE)))

VIVE_MUX_READ(vmo_attachments_has_attachment, ViveMuxOfAddAttachments, !!(s->attachment))

VIVE_MUX_APPLY(vmo_attachments_averror, ViveMuxOfAddAttachments, (s->err = AVERROR(ENOMEM)))

VIVE_MUX_APPLY(vmo_attachments_avio_read, ViveMuxOfAddAttachments, (s->err = avio_read(s->pb, s->attachment, s->len)))

bool vmo_attachments_log_error_reading_attachment_file(uint64_t state)
{
    ViveMuxOfAddAttachments *s = (ViveMuxOfAddAttachments *)(uintptr_t)state;
    av_log(s->mux, AV_LOG_FATAL, "Error reading attachment file %s: %s\n",
                       s->o->attachments[s->i], av_err2str(s->err));
    return true;
}

VIVE_MUX_READ(vmo_attachments_read_len, ViveMuxOfAddAttachments, (uint64_t)(s->len))

bool vmo_attachments_log_could_not_read_all(uint64_t state)
{
    ViveMuxOfAddAttachments *s = (ViveMuxOfAddAttachments *)(uintptr_t)state;
    av_log(s->mux, AV_LOG_FATAL, "Could not read all %"PRId64" bytes for "
                       "attachment file %s\n", s->len, s->o->attachments[s->i]);
    s->err = AVERROR(EIO);
    return true;
}

VIVE_MUX_APPLY(vmo_attachments_avio_closep, ViveMuxOfAddAttachments, (avio_closep(&s->pb)))

bool vmo_attachments_memset(uint64_t state)
{
    ViveMuxOfAddAttachments *s = (ViveMuxOfAddAttachments *)(uintptr_t)state;
    memset(s->attachment + s->len, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    av_log(s->mux, AV_LOG_VERBOSE, "Creating attachment stream from file %s\n",
                   s->o->attachments[s->i]);
    s->attachment_filename = av_strdup(s->o->attachments[s->i]);
    return true;
}

VIVE_MUX_READ(vmo_attachments_has_attachment_filename, ViveMuxOfAddAttachments, !!(s->attachment_filename))

VIVE_MUX_APPLY(vmo_attachments_free, ViveMuxOfAddAttachments, (av_free(s->attachment)))

VIVE_MUX_APPLY(vmo_attachments_ost_add, ViveMuxOfAddAttachments, (s->err = ost_add(s->mux, s->o, AVMEDIA_TYPE_ATTACHMENT, NULL, NULL, NULL, &s->ost)))

bool vmo_attachments_free_2(uint64_t state)
{
    ViveMuxOfAddAttachments *s = (ViveMuxOfAddAttachments *)(uintptr_t)state;
    av_free(s->attachment_filename);
    av_freep(&s->attachment);
    return true;
}

bool vmo_attachments_ms_from_ost(uint64_t state)
{
    ViveMuxOfAddAttachments *s = (ViveMuxOfAddAttachments *)(uintptr_t)state;
    s->ms = ms_from_ost(s->ost);
    s->ost->attachment_filename       = s->attachment_filename;
    s->ms->par_in->extradata          = s->attachment;
    s->ms->par_in->extradata_size     = s->len;
    s->p = strrchr(s->o->attachments[s->i], '/');
    av_dict_set(&s->ost->st->metadata, "filename", (s->p && *s->p) ? s->p + 1 : s->o->attachments[s->i], AV_DICT_DONT_OVERWRITE);
    return true;
}

VIVE_MUX_APPLY(vmo_attachments_advance_i, ViveMuxOfAddAttachments, (s->i++))
