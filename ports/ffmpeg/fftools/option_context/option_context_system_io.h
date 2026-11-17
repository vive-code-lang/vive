/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked input setup. */

bool voc_parse_limit(uint64_t opt, uint64_t arg, uint64_t *code, uint64_t *seconds)
{
    double limit = 0;
    *code = parse_number((const char *)(uintptr_t)opt, (const char *)(uintptr_t)arg, OPT_TYPE_INT64, 0, INT_MAX, &limit);
    *seconds = (int64_t)limit;
    return true;
}

bool voc_set_limit(uint64_t soft, uint64_t hard, uint64_t *failed)
{
    #if HAVE_SETRLIMIT
    struct rlimit rl = { .rlim_cur = (rlim_t)soft, .rlim_max = (rlim_t)hard };
    *failed = setrlimit(RLIMIT_CPU, &rl);
    #else
    *failed = 0;
    #endif
    return true;
}

bool voc_limit_error(void)
{
    perror("setrlimit");
    return true;
}

bool voc_limit_unsupported(uint64_t opt)
{
    av_log(NULL, AV_LOG_WARNING, "-%s not implemented on this OS\n", (const char *)(uintptr_t)opt);
    return true;
}
