/* SPDX-License-Identifier: LGPL-2.1-or-later */
static void handle_pk_parse_error(URLContext *h, int ret)
{
    switch (ret) {
    case MBEDTLS_ERR_PK_FILE_IO_ERROR:
        av_log(h, AV_LOG_ERROR, "Read of key file failed. Is it actually there, are the access permissions correct?\n");
        break;
    case MBEDTLS_ERR_PK_PASSWORD_REQUIRED:
        av_log(h, AV_LOG_ERROR, "A password for the private key is missing.\n");
        break;
    case MBEDTLS_ERR_PK_PASSWORD_MISMATCH:
        av_log(h, AV_LOG_ERROR, "The given password for the private key is wrong.\n");
        break;
    default:
        av_log(h, AV_LOG_ERROR, "mbedtls_pk_parse_key returned -0x%x\n", -ret);
        break;
    }
}

static void handle_handshake_error(URLContext *h, int ret)
{
    switch (ret) {
#if MBEDTLS_VERSION_MAJOR < 3
    case MBEDTLS_ERR_SSL_NO_USABLE_CIPHERSUITE:
        av_log(h, AV_LOG_ERROR, "None of the common ciphersuites is usable. Was the local certificate correctly set?\n");
        break;
#else
    case MBEDTLS_ERR_SSL_HANDSHAKE_FAILURE:
        av_log(h, AV_LOG_ERROR, "TLS handshake failed.\n");
        break;
    case MBEDTLS_ERR_SSL_BAD_PROTOCOL_VERSION:
        av_log(h, AV_LOG_ERROR, "TLS protocol version mismatch.\n");
        break;
#endif
    case MBEDTLS_ERR_SSL_FATAL_ALERT_MESSAGE:
        av_log(h, AV_LOG_ERROR, "A fatal alert message was received from the peer, has the peer a correct certificate?\n");
        break;
    case MBEDTLS_ERR_SSL_CA_CHAIN_REQUIRED:
        av_log(h, AV_LOG_ERROR, "No CA chain is set, but required to operate. Was the CA correctly set?\n");
        break;
    case MBEDTLS_ERR_SSL_INTERNAL_ERROR:
        av_log(h, AV_LOG_ERROR, "Internal error encountered.\n");
        break;
    case MBEDTLS_ERR_NET_CONN_RESET:
        av_log(h, AV_LOG_ERROR, "TLS handshake was aborted by peer.\n");
        break;
    case MBEDTLS_ERR_X509_CERT_VERIFY_FAILED:
        av_log(h, AV_LOG_ERROR, "Certificate verification failed.\n");
        break;
    default:
        av_log(h, AV_LOG_ERROR, "mbedtls_ssl_handshake returned -0x%x\n", -ret);
        break;
    }
}


bool ff_vive_mbed_failure(uint64_t ref,uint64_t stage,uint64_t raw)
{
    MbedOp *op=(MbedOp *)(uintptr_t)ref;
    static const char *const names[]={
        NULL,"psa_crypto_init",NULL,NULL,"mbedtls_x509_crt_parse_file for CA cert",
        "mbedtls_x509_crt_parse_file for own cert","mbedtls_x509_crt_parse for own cert",
        "mbedtls_ctr_drbg_seed",NULL,NULL,"failed to generate priv_key,",
        "failed to generate cert,","failed to parse generated cert,","mbedtls_ssl_config_defaults",
        NULL,NULL,NULL,"mbedtls_ssl_conf_own_cert",NULL,
        "mbedtls_ssl_conf_dtls_srtp_protection_profiles","mbedtls_ssl_setup","mbedtls_ssl_set_hostname",
    };
    if (stage==29) handle_handshake_error(op->h,(int)raw);
    else if (stage==8 || stage==9) handle_pk_parse_error(op->h,(int)raw);
    else if (stage==25) {
        av_log(op->h,AV_LOG_ERROR,"mbedtls_ssl_get_verify_result reported problems with the certificate verification, returned flags: %"PRIu32"\n",(uint32_t)raw);
        if (raw&MBEDTLS_X509_BADCERT_NOT_TRUSTED)
            av_log(op->h,AV_LOG_ERROR,"The certificate is not correctly signed by the trusted CA.\n");
    }
#ifndef MBEDTLS_SSL_DTLS_SRTP
    else if (stage==19) av_log(op->h,AV_LOG_ERROR,"DTLS-SRTP is not supported in this mbedtls build\n");
#endif
    else if (stage<FF_ARRAY_ELEMS(names) && names[stage]) av_log(op->h,AV_LOG_ERROR,"%s returned %d\n",names[stage],(int)raw);
    return true;
}
