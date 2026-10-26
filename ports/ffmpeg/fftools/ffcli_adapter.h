/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included in FFmpeg cmdutils.c beside its private registry and group operations. */
#include "ffcli.h"

typedef struct FFCLIHost {
    OptionParseContext *ctx;
    char **argv;
    const OptionDef *options;
    const OptionGroupDef *groups;
    int nb_groups;
    int group;
    const OptionDef *option;
} FFCLIHost;

static const OptionDef *ffcli_find(const OptionDef *def, const char *key)
{
    uint64_t start, length;
    if (!vive_ff_cli_key((const uint8_t *)key, strlen(key), &start, &length))
        return NULL;
    for (; def->name; def++)
        if (strlen(def->name) == length && !memcmp(key + start, def->name, length))
            return def;
    return NULL;
}

static bool ffcli_result(int ret, uint64_t *why)
{
    if (ret >= 0)
        return true;
    *why = -(int64_t)ret;
    return false;
}

bool ffcli_read(uint64_t host, uint64_t i, uint64_t *a, uint64_t *b, uint64_t *c)
{
    FFCLIHost *h = (void *)(uintptr_t)host;
    const unsigned char *s = (const unsigned char *)h->argv[i];
    av_log(NULL, AV_LOG_DEBUG, "Reading option '%s' ...", s);
    *a = s[0];
    *b = *a ? s[1] : 0;
    *c = *b ? s[2] : 0;
    return true;
}

bool ffcli_lookup(uint64_t host, uint64_t i, uint64_t *role)
{
    FFCLIHost *h = (void *)(uintptr_t)host;
    const char *key = h->argv[i] + 1;
    h->group = match_group_separator(h->groups, h->nb_groups, key);
    if (h->group >= 0) {
        *role = 1;
    } else {
        h->option = ffcli_find(h->options, key);
        *role = !h->option ? 0 : h->option->flags & OPT_EXIT ? 4 :
                opt_has_arg(h->option) ? 3 : 2;
    }
    return true;
}

bool ffcli_group(uint64_t host, uint64_t i, uint64_t named, uint64_t *why)
{
    FFCLIHost *h = (void *)(uintptr_t)host;
    int group = named ? h->group : 0;
    const char *arg = h->argv[i];
    if (!ffcli_result(finish_group(h->ctx, group, arg), why))
        return false;
    if (named)
        av_log(NULL, AV_LOG_DEBUG, " matched as %s with argument '%s'.\n", h->groups[group].name, arg);
    else
        av_log(NULL, AV_LOG_DEBUG, " matched as %s.\n", h->groups[group].name);
    return true;
}

bool ffcli_add(uint64_t host, uint64_t i, uint64_t value, uint64_t *why)
{
    FFCLIHost *h = (void *)(uintptr_t)host;
    const char *arg = value == 2 ? h->argv[i + 1] : value ? "1" : "0";
    if (!ffcli_result(add_opt(h->ctx, h->option, h->argv[i] + 1, arg), why))
        return false;
    if (value)
        av_log(NULL, AV_LOG_DEBUG, " matched as option '%s' (%s) with argument '%s'.\n",
               h->option->name, h->option->help, arg);
    else
        av_log(NULL, AV_LOG_DEBUG, " matched as option '%s' (%s) with argument 0.\n",
               h->option->name, h->option->help);
    return true;
}

bool ffcli_avopt(uint64_t host, uint64_t i, uint64_t *matched, uint64_t *why)
{
    FFCLIHost *h = (void *)(uintptr_t)host;
    const char *opt = h->argv[i] + 1, *arg = h->argv[i + 1];
    int ret = opt_default(NULL, opt, arg);
    *matched = ret >= 0;
    if (*matched)
        av_log(NULL, AV_LOG_DEBUG, " matched as AVOption '%s' with argument '%s'.\n", opt, arg);
    else if (ret != AVERROR_OPTION_NOT_FOUND) {
        av_log(NULL, AV_LOG_ERROR, "Error parsing option '%s' with argument '%s'.\n", opt, arg);
        return ffcli_result(ret, why);
    }
    return true;
}

bool ffcli_negative(uint64_t host, uint64_t i, uint64_t *found)
{
    FFCLIHost *h = (void *)(uintptr_t)host;
    h->option = ffcli_find(h->options, h->argv[i] + 3);
    *found = h->option && h->option->type == OPT_TYPE_BOOL;
    return true;
}

bool ffcli_error(uint64_t host, uint64_t i, uint64_t missing, uint64_t *why)
{
    FFCLIHost *h = (void *)(uintptr_t)host;
    av_log(NULL, AV_LOG_ERROR, missing ? "Missing argument for option '%s'.\n" :
           "Unrecognized option '%s'.\n", h->argv[i] + 1);
    *why = missing ? EINVAL : -(int64_t)AVERROR_OPTION_NOT_FOUND;
    return true;
}
