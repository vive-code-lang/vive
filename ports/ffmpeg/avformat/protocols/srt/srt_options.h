/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* AVOption storage and libsrt's socket-option value types. The checked
 * transport chooses which settings to forward and converts their units. */
enum SRTStorage { SRT_INT, SRT_I64, SRT_I64_TO_INT, SRT_STRING, SRT_ONE, SRT_LINGER };
typedef struct ViveSRTOption {
    SRT_SOCKOPT option;
    const char *name;
    ptrdiff_t offset;
    enum SRTStorage storage;
} ViveSRTOption;
#define SRT_FIELD(opt, field, kind) { opt, #opt, offsetof(SRTContext, field), kind }
#define SRT_CONST(opt) { opt, #opt, 0, SRT_ONE }
static const ViveSRTOption vive_srt_options[] = {
    SRT_CONST(SRTO_RENDEZVOUS),
    SRT_FIELD(SRTO_TRANSTYPE, transtype, SRT_INT),
    SRT_FIELD(SRTO_MAXBW, maxbw, SRT_I64),
    SRT_FIELD(SRTO_PBKEYLEN, pbkeylen, SRT_INT),
    SRT_FIELD(SRTO_PASSPHRASE, passphrase, SRT_STRING),
#if SRT_VERSION_VALUE >= 0x010302
#if SRT_VERSION_VALUE >= 0x010401
    SRT_FIELD(SRTO_ENFORCEDENCRYPTION, enforced_encryption, SRT_INT),
#else
    SRT_FIELD(SRTO_STRICTENC, enforced_encryption, SRT_INT),
#endif
    SRT_FIELD(SRTO_KMREFRESHRATE, kmrefreshrate, SRT_INT),
    SRT_FIELD(SRTO_KMPREANNOUNCE, kmpreannounce, SRT_INT),
    SRT_FIELD(SRTO_SNDDROPDELAY, snddropdelay, SRT_I64_TO_INT),
#else
    {0}, {0}, {0}, {0},
#endif
    SRT_FIELD(SRTO_MSS, mss, SRT_INT),
    SRT_FIELD(SRTO_FC, ffs, SRT_INT),
    SRT_FIELD(SRTO_IPTTL, ipttl, SRT_INT),
    SRT_FIELD(SRTO_IPTOS, iptos, SRT_INT),
    SRT_FIELD(SRTO_LATENCY, latency, SRT_I64_TO_INT),
    SRT_FIELD(SRTO_RCVLATENCY, rcvlatency, SRT_I64_TO_INT),
    SRT_FIELD(SRTO_PEERLATENCY, peerlatency, SRT_I64_TO_INT),
    SRT_FIELD(SRTO_TLPKTDROP, tlpktdrop, SRT_INT),
    SRT_FIELD(SRTO_NAKREPORT, nakreport, SRT_INT),
    SRT_FIELD(SRTO_CONNTIMEO, connect_timeout, SRT_I64_TO_INT),
    SRT_FIELD(SRTO_SNDBUF, sndbuf, SRT_INT),
    SRT_FIELD(SRTO_RCVBUF, rcvbuf, SRT_INT),
    SRT_FIELD(SRTO_LOSSMAXTTL, lossmaxttl, SRT_INT),
    SRT_FIELD(SRTO_MINVERSION, minversion, SRT_INT),
    SRT_FIELD(SRTO_STREAMID, streamid, SRT_STRING),
#if SRT_VERSION_VALUE >= 0x010401
    SRT_FIELD(SRTO_CONGESTION, smoother, SRT_STRING),
#else
    SRT_FIELD(SRTO_SMOOTHER, smoother, SRT_STRING),
#endif
    SRT_FIELD(SRTO_MESSAGEAPI, messageapi, SRT_INT),
    SRT_FIELD(SRTO_PAYLOADSIZE, payload_size, SRT_INT),
    SRT_CONST(SRTO_SENDER),
    SRT_FIELD(SRTO_TSBPDMODE, tsbpd, SRT_INT),
    SRT_FIELD(SRTO_LINGER, linger, SRT_LINGER),
    SRT_FIELD(SRTO_INPUTBW, inputbw, SRT_I64),
    SRT_FIELD(SRTO_OHEADBW, oheadbw, SRT_INT),
};
#undef SRT_FIELD
#undef SRT_CONST

bool ff_vive_srt_option_value(uint64_t ref, uint64_t id, uint64_t *available, uint64_t *value)
{
    const ViveSRTOption *o = &vive_srt_options[id];
    const uint8_t *base = (const uint8_t *)SRT_STATE + o->offset;
    *available = o->name != NULL;
    *value = 0;
    if (!*available) return true;
    switch (o->storage) {
    case SRT_I64: case SRT_I64_TO_INT: *value = *(const int64_t *)base; break;
    case SRT_INT: case SRT_LINGER: { int val; memcpy(&val,base,sizeof(val)); *value = val; break; }
    case SRT_STRING: *value = *(char * const *)base ? 0 : UINT64_MAX; break;
    case SRT_ONE: *value = 1; break;
    }
    return true;
}
bool ff_vive_srt_option(uint64_t ref, uint64_t fd, uint64_t id, uint64_t value, uint64_t *result)
{
    const ViveSRTOption *o = &vive_srt_options[id];
    int narrow = value;
    int64_t wide = value;
    struct linger linger;
    const void *data = &narrow;
    int size = sizeof(narrow);
    if (o->storage == SRT_I64) {
        data = &wide; size = sizeof(wide);
    } else if (o->storage == SRT_STRING) {
        const char *str = *(char **)((uint8_t *)SRT_STATE + o->offset);
        data = str; size = strlen(str);
    } else if (o->storage == SRT_LINGER) {
        linger.l_onoff = narrow > 0; linger.l_linger = narrow;
        data = &linger; size = sizeof(linger);
    }
    int rc = srt_setsockopt(fd,0,o->option,data,size);
    if (rc < 0) av_log(SRT_JOB->h,AV_LOG_ERROR,"failed to set option %s on socket: %s\n",o->name,srt_getlasterror_str());
    *result = rc;
    return true;
}
