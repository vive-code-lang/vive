/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg log format strings, copyright 2007–2008 Ian Caulfield.
 */
bool ff_vive_mlp_event(uint64_t job, uint64_t event, uint64_t a, uint64_t b)
{
    static const struct { int level; const char *message; } messages[] = {
        [1] = { AV_LOG_ERROR, "packet too short, unable to read major sync\n" },
        [2] = { AV_LOG_ERROR, "major sync info header checksum error\n" },
        [5] = { AV_LOG_ERROR, "invalid/unknown bits per sample\n" },
        [6] = { AV_LOG_ERROR, "Channel group 2 cannot have more bits per sample than group 1.\n" },
        [7] = { AV_LOG_ERROR, "Channel groups with differing sample rates are not currently supported.\n" },
        [8] = { AV_LOG_ERROR, "invalid/unknown sampling rate\n" },
        [9] = { AV_LOG_ERROR, "Sampling rate %d is greater than the supported maximum (%d).\n" },
        [10] = { AV_LOG_ERROR, "Block size %d is greater than the supported maximum (%d).\n" },
        [11] = { AV_LOG_ERROR, "Block size pow2 %d is greater than the supported maximum (%d).\n" },
        [12] = { AV_LOG_ERROR, "MLP only supports up to 2 substreams.\n" },
        [16] = { AV_LOG_ERROR, "restart header sync incorrect (got 0x%04x)\n" },
        [17] = { AV_LOG_ERROR, "MLP must have 0x31ea sync word.\n" },
        [18] = { AV_LOG_ERROR, "Max matrix channel cannot be greater than %d.\n" },
        [21] = { AV_LOG_WARNING, "Lossless check failed - expected %02x, calculated %02x.\n" },
        [23] = { AV_LOG_ERROR, "restart header checksum error\n" },
        [31] = { AV_LOG_ERROR, "Filters may change only once per access unit.\n" },
        [33] = { AV_LOG_ERROR, "%cIR filter coeff_bits must be between 1 and 16.\n" },
        [34] = { AV_LOG_ERROR, "Sum of coeff_bits and coeff_shift for %cIR filter must be 16 or less.\n" },
        [35] = { AV_LOG_ERROR, "FIR filter has state data specified.\n" },
        [36] = { AV_LOG_ERROR, "Matrices may change only once per access unit.\n" },
        [37] = { AV_LOG_ERROR, "Number of primitive matrices cannot be greater than %d.\n" },
        [38] = { AV_LOG_ERROR, "Invalid channel %d specified as output from matrix.\n" },
        [39] = { AV_LOG_ERROR, "Too many fractional bits specified.\n" },
        [40] = { AV_LOG_ERROR, "Total filter orders too high.\n" },
        [41] = { AV_LOG_ERROR, "FIR and IIR filters must use the same precision.\n" },
        [42] = { AV_LOG_ERROR, "Invalid huff_lsbs.\n" },
        [43] = { AV_LOG_ERROR, "Invalid blocksize.\n" },
        [45] = { AV_LOG_ERROR, "quant_step_size larger than huff_lsbs\n" },
        [47] = { AV_LOG_ERROR, "too many audio samples in frame\n" },
        [48] = { AV_LOG_ERROR, "block data length mismatch\n" },
        [49] = { AV_LOG_ERROR, "channel count mismatch\n" },
        [50] = { AV_LOG_ERROR, "No samples to output.\n" },
        [51] = { AV_LOG_WARNING, "Stream parameters not seen; skipping frame.\n" },
        [52] = { AV_LOG_ERROR, "There must be no extraword for MLP.\n" },
        [53] = { AV_LOG_ERROR, "Insufficient data for headers\n" },
        [54] = { AV_LOG_ERROR, "Invalid nonrestart_substr.\n" },
        [55] = { AV_LOG_ERROR, "Indicated length of substream %d data goes off end of packet.\n" },
        [56] = { AV_LOG_ERROR, "Indicated end offset of substream %d data is smaller than calculated start offset.\n" },
        [57] = { AV_LOG_ERROR, "Parity check failed.\n" },
        [58] = { AV_LOG_DEBUG, "Previous substream(%d) channels overlaps current substream(%d) channels, skipping.\n" },
        [59] = { AV_LOG_DEBUG, "Current substream(%d) channels overlaps final substream(%d) channels, skipping.\n" },
        [60] = { AV_LOG_DEBUG, "End of stream indicated.\n" },
        [61] = { AV_LOG_ERROR, "Substream %d parity check failed.\n" },
        [62] = { AV_LOG_ERROR, "Substream %d checksum failed.\n" },
        [63] = { AV_LOG_ERROR, "No restart header present in substream %d.\n" },
        [64] = { AV_LOG_ERROR, "substream %d length mismatch\n" },
        [65] = { AV_LOG_WARNING, "Invalid downmix layout\n" },
    };
    AVCodecContext *ctx = mlp_job(job)->ctx;
    switch (event) {
    case 13: avpriv_request_sample(ctx, "%d substreams (more than the maximum supported by the decoder)", (int)a); break;
    case 14: avpriv_request_sample(ctx, "unexpected stream_type %X in MLP", (unsigned)a); break;
    case 15: avpriv_request_sample(ctx, "unexpected stream_type %X in !MLP", (unsigned)a); break;
    case 19: avpriv_request_sample(ctx, "%d channels (more than the maximum supported by the decoder)", (int)a); break;
    case 20: av_log(ctx, AV_LOG_DEBUG, "Extracting %d-channel downmix (0x%"PRIx64") from substream %d. Further substreams will be skipped.\n",
                    (int)a, b >> 8, (int)(b & 255)); break;
    case 22: avpriv_request_sample(ctx, "Assignment of matrix channel %d to invalid output channel %d",
                                   (int)a, b == UINT64_MAX ? AVERROR(EINVAL) : (int)b); break;
    case 32: av_log(ctx, AV_LOG_ERROR, "%cIR filter order %d is greater than maximum %d.\n",
                    a ? 'I' : 'F', (int)b, a ? 4 : 8); break;
    case 44: avpriv_request_sample(ctx, "Negative output_shift"); break;
    case 46: avpriv_request_sample(ctx, "Substreams with VLC block size check info"); break;
    default:
        if (messages[event].message) {
            int first = (event == 33 || event == 34) ? (a ? 'I' : 'F') : (int)a;
            av_log(ctx, messages[event].level, messages[event].message, first, (int)b);
        }
    }
    return true;
}
