vcq_src := $(dir $(lastword $(MAKEFILE_LIST)))client.c
vcq_public := coding_tree_unit decode_neighbour set_neighbour_available ctu_free_cus get_qPy ep_init_stat_coeff channel_range
vcq_private := $(foreach n,$(vcq_public),-Dff_vvc_$(n)=stock_ff_vvc_$(n))
vcq_bins := -Dff_vvc_cu_qp_delta_abs=sample_abs -Dff_vvc_cu_qp_delta_sign_flag=sample_sign

vvc-quant-client: $(vcq_src) $(STOCK_SOURCE)/libavcodec/vvc/ctu.c $(SRC_PATH)/libavcodec/vvc/ctu.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H $(vcq_bins) -c "$(SRC_PATH)/libavcodec/vvc/ctu.c" -o vvc-quant-candidate.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -DVVC_STOCK_CTU='"$(STOCK_SOURCE)/libavcodec/vvc/ctu.c"' -DHAVE_AV_CONFIG_H $(vcq_private) $(vcq_bins) -c "$<" -o vvc-quant-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-quant-candidate.o vvc-quant-client.o $(FF_EXTRALIBS))
