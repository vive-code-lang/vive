/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included immediately before parse_optgroup in pinned cmdutils.c. */
#include "ffcli.h"

typedef struct FFCLIApply {
    void *options;
    OptionGroup *group;
    const OptionDef *defs;
} FFCLIApply;

bool ffcli_flags(uint64_t host, uint64_t i, uint64_t *flags)
{
    FFCLIApply *h = (void *)(uintptr_t)host;
    *flags = (unsigned)h->group->opts[i].opt->flags;
    return true;
}

bool ffcli_wrong_group(uint64_t host, uint64_t i, uint64_t *why)
{
    FFCLIApply *h = (void *)(uintptr_t)host;
    const Option *o = &h->group->opts[i];
    av_log(NULL, AV_LOG_ERROR, "Option %s (%s) cannot be applied to "
           "%s %s -- you are trying to apply an input option to an "
           "output file or vice versa. Move this option before the "
           "file it belongs to.\n", o->key, o->opt->help,
           h->group->group_def->name, h->group->arg);
    *why = EINVAL;
    return true;
}

bool ffcli_write(uint64_t host, uint64_t i, uint64_t *why)
{
    FFCLIApply *h = (void *)(uintptr_t)host;
    const Option *o = &h->group->opts[i];
    int ret;
    av_log(NULL, AV_LOG_DEBUG, "Applying option %s (%s) with argument %s.\n",
           o->key, o->opt->help, o->val);
    ret = write_option(h->options, o->opt, o->key, o->val, h->defs);
    if (ret < 0)
        *why = -(int64_t)ret;
    return ret >= 0;
}
