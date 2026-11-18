vci_src := $(dir $(lastword $(MAKEFILE_LIST)))client.c
vci_public := coding_tree_unit decode_neighbour set_neighbour_available ctu_free_cus get_qPy ep_init_stat_coeff channel_range
vci_private := $(foreach n,$(vci_public),-Dff_vvc_$(n)=stock_ff_vvc_$(n))
vci_bins := -Dff_vvc_intra_luma_mpm_flag=script_mpm -Dff_vvc_intra_luma_not_planar_flag=script_planar -Dff_vvc_intra_luma_mpm_idx=script_index -Dff_vvc_intra_luma_mpm_remainder=script_remainder -Dff_vvc_lfnst_idx=script_lfnst -Dff_vvc_mts_idx=script_mts

vvc-intra-syntax-client: $(vci_src) $(STOCK_SOURCE)/libavcodec/vvc/ctu.c $(SRC_PATH)/libavcodec/vvc/ctu.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H $(vci_bins) -c "$(SRC_PATH)/libavcodec/vvc/ctu.c" -o vvc-intra-syntax-candidate.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -DVVC_STOCK_CTU='"$(STOCK_SOURCE)/libavcodec/vvc/ctu.c"' -DHAVE_AV_CONFIG_H $(vci_private) $(vci_bins) -c "$<" -o vvc-intra-syntax-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-intra-syntax-candidate.o vvc-intra-syntax-client.o $(FF_EXTRALIBS))
