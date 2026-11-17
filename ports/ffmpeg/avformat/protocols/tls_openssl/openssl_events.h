/* SPDX-License-Identifier: LGPL-2.1-or-later */
static void openssl_info_callback(const SSL *ssl, int where, int ret)
{
    static const char *const events[] = { "", "Info", "Alert" };
    static const char *const methods[] = { "undefined", "SSL_connect", "SSL_accept", "read", "write" };
    uint64_t kind, method;
    if (vive_url_ossl_event(!!(where & SSL_ST_CONNECT), !!(where & SSL_ST_ACCEPT), !!(where & SSL_CB_LOOP),
                            !!(where & SSL_CB_ALERT), !!(where & SSL_CB_READ), &kind, &method) && kind) {
        av_log(SSL_get_ex_data(ssl, 0), AV_LOG_DEBUG, "%s method=%s state=%s(%s), where=%d, ret=%d\n",
               events[kind], methods[method], SSL_state_string(ssl), SSL_state_string_long(ssl), where, ret);
    }
}
