/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_listing_text(const uint8_t *text, size_t n) { fwrite(text,1,n,stdout); return true; }
bool ff_vive_listing_char(uint64_t c) { putchar(c); return true; }
bool ff_vive_listing_string(uint64_t address) { fputs((const char *)(uintptr_t)address, stdout); return true; }
bool ff_vive_listing_info(uint64_t id, uint64_t *flags, uint64_t *name, uint64_t *unique)
{ *flags=sections[id].flags; *name=(uintptr_t)sections[id].name; *unique=(uintptr_t)sections[id].unique_name; return true; }

static int ff_vive_probe_filename_option(const char **slot, const char *arg, const char *kind)
{
    uint64_t action;
    av_assert0(vive_ffprobe_filename((const uint8_t *)arg,strlen(arg),*slot != NULL,&action));
    if (!action) {
        av_log(NULL,AV_LOG_ERROR,"Argument '%s' provided as %s filename, but '%s' was already specified.\n",arg,kind,*slot);
        return AVERROR(EINVAL);
    }
    *slot=av_strdup(action==2 ? "fd:" : arg);
    return *slot ? 0 : AVERROR(ENOMEM);
}
