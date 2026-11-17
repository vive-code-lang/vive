/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool VIVE_TX_ROOT(vive_tx_table_once)(uint64_t radix, uint64_t index)
{
    if (radix)
        ff_thread_once(&sr_tabs_init_once[index], sr_tabs_init_funcs[index]);
    else
        ff_thread_once(&nptwo_tabs_init_once[index], nptwo_tabs_init_data[index].func);
    return true;
}
