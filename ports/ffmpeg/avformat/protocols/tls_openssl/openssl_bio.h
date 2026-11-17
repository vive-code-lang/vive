/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int ossl_bio_io(OpenSSLURL *op, int write, int len)
{
    TLSContext *c = op->c;
    uint64_t ret;
    bool first_peer = c->tls_shared.is_dtls && c->tls_shared.listen && !c->dest_addr_len;
    return vive_url_ossl_bio_io((uintptr_t)op, write, len, first_peer, AVERROR_EXIT, AVERROR(EAGAIN), &ret)
           ? (int)ret : AVERROR_BUG;
}

static int url_bio_bread(BIO *b, char *buf, int len)
{
    OpenSSLURL op = { .bio=b, .c=BIO_get_data(b), .dst=(uint8_t *)buf };
    return ossl_bio_io(&op, 0, len);
}

static int url_bio_bwrite(BIO *b, const char *buf, int len)
{
    OpenSSLURL op = { .bio=b, .c=BIO_get_data(b), .src=(const uint8_t *)buf };
    return ossl_bio_io(&op, 1, len);
}

static long url_bio_ctrl(BIO *b, int cmd, long num, void *ptr)
{
    OpenSSLURL op = { .bio=b };
    uint64_t ret;
    return vive_url_ossl_bio_ctrl((uintptr_t)&op, cmd, BIO_CTRL_FLUSH, &ret) ? (long)ret : 0;
}
