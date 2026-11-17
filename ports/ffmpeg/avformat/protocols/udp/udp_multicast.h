/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_udp_ttl(uint64_t ref, uint64_t value, uint64_t narrow, uint64_t *status)
{
    UdpIO *io = (UdpIO *)(uintptr_t)ref;
    int level, cmd, wide = (int)value;
    uint8_t byte = value;
    switch (io->s->dest_addr.ss_family) {
#ifdef IP_MULTICAST_TTL
    case AF_INET: level = IPPROTO_IP; cmd = IP_MULTICAST_TTL; break;
#endif
#ifdef IPV6_MULTICAST_HOPS
    case AF_INET6: level = IPPROTO_IPV6; cmd = IPV6_MULTICAST_HOPS; break;
#endif
    default: *status = 0; return true;
    }
    *status = setsockopt(io->fd, level, cmd, narrow ? (void *)&byte : (void *)&wide,
                         narrow ? sizeof(byte) : sizeof(wide)) < 0 ? ff_neterrno() : 0;
    return true;
}

bool ff_vive_udp_membership(uint64_t ref, uint64_t join, uint64_t *status)
{
    UdpIO *io = (UdpIO *)(uintptr_t)ref;
    struct sockaddr *group = (struct sockaddr *)&io->s->dest_addr, *local = (struct sockaddr *)&io->s->local_addr_storage;
    *status = join ? udp_join_multicast_group(io->fd, group, local, io->h)
                   : udp_leave_multicast_group(io->fd, group, local, io->h);
    return true;
}

bool ff_vive_udp_filter_counts(uint64_t ref, uint64_t *include, uint64_t *exclude)
{
    IPSourceFilters *f = &((UdpIO *)(uintptr_t)ref)->s->filters;
    *include = f->nb_include_addrs;
    *exclude = f->nb_exclude_addrs;
    return true;
}

bool ff_vive_udp_group_modes(uint64_t ref, uint64_t *ipv4, uint64_t *v4, uint64_t *v6)
{
    *ipv4 = ((UdpIO *)(uintptr_t)ref)->s->dest_addr.ss_family == AF_INET;
    *v4 = *v6 = 0;
#if HAVE_STRUCT_IP_MREQ_SOURCE && defined(IP_BLOCK_SOURCE)
    *v4 = 1;
#endif
#if HAVE_STRUCT_GROUP_SOURCE_REQ && defined(MCAST_BLOCK_SOURCE)
    *v6 = 1;
#endif
    return true;
}

static struct sockaddr_storage *udp_source_at(UDPContext *s, uint64_t include, uint64_t index)
{
    return include ? &s->filters.include_addrs[index] : &s->filters.exclude_addrs[index];
}

bool ff_vive_udp_source_family(uint64_t ref, uint64_t include, uint64_t index, uint64_t *ipv4)
{
    *ipv4 = udp_source_at(((UdpIO *)(uintptr_t)ref)->s, include, index)->ss_family == AF_INET;
    return true;
}

bool ff_vive_udp_apply_source(uint64_t ref, uint64_t include, uint64_t index, uint64_t *status)
{
    UdpIO *io = (UdpIO *)(uintptr_t)ref;
    UDPContext *s = io->s;
    struct sockaddr_storage *source = udp_source_at(s, include, index);
    int ret = -1;
    const char *name = NULL;
    if (s->dest_addr.ss_family == AF_INET) {
#if HAVE_STRUCT_IP_MREQ_SOURCE && defined(IP_BLOCK_SOURCE)
        struct ip_mreq_source req = {
            .imr_multiaddr = ((struct sockaddr_in *)&s->dest_addr)->sin_addr,
            .imr_interface = ((struct sockaddr_in *)&s->local_addr_storage)->sin_addr,
            .imr_sourceaddr = ((struct sockaddr_in *)source)->sin_addr,
        };
        name = include ? "setsockopt(IP_ADD_SOURCE_MEMBERSHIP)" : "setsockopt(IP_BLOCK_SOURCE)";
        ret = setsockopt(io->fd, IPPROTO_IP, include ? IP_ADD_SOURCE_MEMBERSHIP : IP_BLOCK_SOURCE, &req, sizeof(req));
#endif
    } else {
#if HAVE_STRUCT_GROUP_SOURCE_REQ && defined(MCAST_BLOCK_SOURCE)
        struct group_source_req req = { 0 };
        memcpy(&req.gsr_group, &s->dest_addr, s->dest_addr_len);
        memcpy(&req.gsr_source, source, sizeof(*source));
        name = include ? "setsockopt(MCAST_JOIN_SOURCE_GROUP)" : "setsockopt(MCAST_BLOCK_SOURCE)";
        ret = setsockopt(io->fd, IPPROTO_IPV6, include ? MCAST_JOIN_SOURCE_GROUP : MCAST_BLOCK_SOURCE, &req, sizeof(req));
#endif
    }
    *status = ret < 0 ? ff_neterrno() : 0;
    if (ret < 0 && name) ff_log_net_error(io->h, AV_LOG_ERROR, name);
    return true;
}

bool ff_vive_udp_source_notice(uint64_t ref, uint64_t kind, uint64_t include, uint64_t index)
{
    URLContext *h = ((UdpIO *)(uintptr_t)ref)->h;
    if (kind) av_log(h, AV_LOG_ERROR, "Source/block address %d is of incorrect protocol family\n", (int)index + 1);
    else av_log(h, AV_LOG_ERROR, "Setting multicast sources only supported for IPv4\n");
    return true;
}
