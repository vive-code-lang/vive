/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_udp.h>

typedef struct IPParse {
    void *log;
    IPSourceFilters *filters;
    const char *text;
    char *token;
    struct addrinfo *resolved;
} IPParse;

static void ip_address(const struct sockaddr_storage *addr, uint64_t *kind, uint64_t *lo, uint64_t *hi)
{
    *kind = *lo = *hi = 0;
    if (addr->ss_family == AF_INET) {
        *kind = 4;
        *lo = ((const struct sockaddr_in *)addr)->sin_addr.s_addr;
    }
#if HAVE_STRUCT_SOCKADDR_IN6
    else if (addr->ss_family == AF_INET6) {
        const uint8_t *bytes = ((const struct sockaddr_in6 *)addr)->sin6_addr.s6_addr;
        *kind = 6;
        memcpy(lo, bytes, 8);
        memcpy(hi, bytes + 8, 8);
    }
#endif
}

bool ff_vive_ip_entry(uint64_t ref, uint64_t include, uint64_t index, uint64_t *family, uint64_t *lo, uint64_t *hi)
{
    IPSourceFilters *s = (IPSourceFilters *)(uintptr_t)ref;
    ip_address(include ? &s->include_addrs[index] : &s->exclude_addrs[index], family, lo, hi);
    return true;
}

int ff_ip_check_source_lists(struct sockaddr_storage *addr, IPSourceFilters *s)
{
    uint64_t family, lo, hi, status;
    ip_address(addr, &family, &lo, &hi);
    return vive_url_ip_filter((uintptr_t)s, family, lo, hi, s->nb_include_addrs, s->nb_exclude_addrs,
                              &status) ? (int)status : 1;
}

bool ff_vive_ip_token(uint64_t ref, uint64_t position, uint64_t *next)
{
    IPParse *p = (IPParse *)(uintptr_t)ref;
    const char *at = p->text + position;
    p->token = av_get_token(&at, ",");
    *next = p->token ? (uint64_t)(at - p->text) : UINT64_MAX;
    return true;
}

bool ff_vive_ip_resolve_token(uint64_t ref, uint64_t *found)
{
    IPParse *p = (IPParse *)(uintptr_t)ref;
    p->resolved = ff_ip_resolve_host(p->log, p->token, 0, SOCK_DGRAM, AF_UNSPEC, 0);
    av_freep(&p->token);
    *found = p->resolved != NULL;
    return true;
}

bool ff_vive_ip_append(uint64_t ref, uint64_t include)
{
    IPParse *p = (IPParse *)(uintptr_t)ref;
    struct sockaddr_storage addr = { 0 };
    struct sockaddr_storage **list = include ? &p->filters->include_addrs : &p->filters->exclude_addrs;
    int *count = include ? &p->filters->nb_include_addrs : &p->filters->nb_exclude_addrs;
    memcpy(&addr, p->resolved->ai_addr, p->resolved->ai_addrlen);
    freeaddrinfo(p->resolved);
    av_dynarray2_add((void **)list, count, sizeof(addr), (const uint8_t *)&addr);
    return *list != NULL;
}

bool ff_vive_ip_counts(uint64_t ref, uint64_t *includes, uint64_t *excludes)
{
    IPSourceFilters *s = ((IPParse *)(uintptr_t)ref)->filters;
    *includes = s->nb_include_addrs;
    *excludes = s->nb_exclude_addrs;
    return true;
}

bool ff_vive_ip_conflict(uint64_t ref)
{
    av_log(((IPParse *)(uintptr_t)ref)->log, AV_LOG_ERROR,
           "Simultaneously including and excluding sources is not supported.\n");
    return true;
}

static int ip_parse_sources_and_blocks(void *log, const char *buf, IPSourceFilters *filters, int include)
{
    IPParse job = { .log = log, .filters = filters, .text = buf };
    uint64_t status;
    return vive_url_ip_parse((uintptr_t)&job, buf ? strlen(buf) : 0, include, AVERROR(EINVAL), AVERROR(ENOMEM),
                             &status) ? (int)status : AVERROR_BUG;
}
