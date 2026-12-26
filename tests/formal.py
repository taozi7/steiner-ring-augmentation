"""SRAP proof obligations. Tested with z3-solver 4.13.3.0.
Run python formal.py from any directory. Use --export DIR to save SMT-LIB and logs.
An obligation has free constants, hence the refutation is universal over its inputs.
Appendix C of the manuscript describes the scope of these checks.
"""
import argparse
from pathlib import Path
import json
import z3 as z

z.set_param(proof=True)
I, R, B = z.Ints, z.Reals, z.Bools
A, O, N, If, Imp = z.And, z.Or, z.Not, z.If, z.Implies
Q = z.RealVal
half, H = Q("1/2"), Q("3/2")
results, commands = [], []


def prove(key, pre, claim, negative=False):
    """Check feasibility of premises and refute conclusion negation.
    Negative controls instead require a genuine countermodel."""
    s = z.Solver()
    s.set(timeout=25000)
    s.add(*pre)
    feasible = s.check()
    if feasible != z.sat:
        raise AssertionError((key, "bad or undetermined assumptions", feasible))
    s.add(N(claim))
    outcome = s.check()
    if outcome != (z.sat if negative else z.unsat):
        raise AssertionError((key, str(outcome),
                              str(s.model()) if outcome == z.sat else s.reason_unknown()))
    rec = dict(id=key, hypotheses="sat", negated_goal=str(outcome))
    if negative:
        rec["counterexample"] = str(s.model())
    else:
        rec["proof_object"] = s.proof() is not None
        if not rec["proof_object"]:
            raise AssertionError(key)
    results.append(rec)
    commands.append("; " + key + "   expected " + str(outcome) + "\n(reset)\n" + s.to_smt2())


def iv(x,l,h):
    return A(l <= x, x <= h)


def btw(x,u,v):
    return O(A(u <= x,x <= v), A(v <= x,x <= u))


def entry(u,v,l,h):
    return A(N(iv(u,l,h)),iv(v,l,h))


def cert():
    u,v,x,l,h,a,b,m,lo,hi,d = I("u v x l h a b m lo hi d")
    prove("C01_shortening", [l<=h,btw(x,u,v),x!=v,entry(x,v,l,h)],entry(u,v,l,h))
    prove("C02_splice", [l<=h,entry(u,v,l,h)],O(entry(u,x,l,h),entry(x,v,l,h)))
    # Tail tracking on a walk: either the prefix or the last edge enters.
    seen_p, seen_e, cp, ce, hit = B("seenPrefix seenEdge certPrefix certEdge hit")
    prove("C03_entered_walk_induction",
          [entry(u,v,l,h),Imp(entry(u,x,l,h),seen_p),Imp(entry(x,v,l,h),seen_e),
           Imp(seen_p,cp),Imp(seen_e,ce),Imp(O(cp,ce),hit)],hit)
    # One old arc can have several supported copies; the supplier is arbitrary.
    arc, pred, copy, cut = I("arc pred copy cut")
    Rel = lambda k: z.Function(k,z.IntSort(),z.IntSort(),z.BoolSort())
    before, after, parent = Rel("preSupport"), Rel("postSupport"), Rel("parent")
    old_in, new_in, cross = Rel("oldEnter"), Rel("newEnter"), Rel("cross")
    x1,x2,x3 = I("x1 x2 x3")
    prove("C04_unbounded_certificate_transfer",[
        z.ForAll([x1,x2], Imp(new_in(x1,x2),
          z.Exists([x3],A(parent(x1,x3),old_in(x3,x2))))),
        z.ForAll([x1,x2], Imp(old_in(x1,x2),
          z.Exists([x3], A(before(x1,x3),cross(x3,x2))))),
        z.ForAll([x1,x2,x3],Imp(A(parent(x1,x2),before(x2,x3)),after(x1,x3))),
        new_in(arc,cut)],
        z.Exists([copy],A(after(arc,copy),cross(copy,cut))))
    prove("C05_reverse_feasibility",
          [z.ForAll([x1], Imp(new_in(x1,cut),z.Exists([x2],A(parent(x1,x2),old_in(x2,cut))))),
           z.Exists([arc],new_in(arc,cut))],
          z.Exists([pred],old_in(pred,cut)))
    p1,p2,p3,y1,y2,y3 = I("p1 p2 p3 y1 y2 y3")
    no_split = [Imp(p1==p2,y1==y2),Imp(p1==p3,y1==y3),Imp(p2==p3,y2==y3)]
    prove("C06_one_predecessor",[p1==x,p2==x,no_split[0]], y1==y2)
    prove("C07_two_predecessors",no_split+[O(p==u,p==v) for p in [p1,p2,p3]],
          N(z.Distinct(y1,y2,y3)))
    prove("C08_zero_predecessors",[Imp(after(arc,copy),before(pred,copy)),
                                    N(before(pred,copy))],N(after(arc,copy)))
    edge = z.Function("physical_id",z.IntSort(),z.IntSort())
    actual = z.Function("actual_cross",z.IntSort(),z.BoolSort())
    live = z.Function("live",z.IntSort(),z.BoolSort())
    prove("C09_physical_deduplication",
          [live(copy),actual(edge(copy))],
          z.Exists([x1],A(actual(x1),z.Exists([x2],A(live(x2),edge(x2)==x1)))))
    prove("C10_three_cut", [m>=1,d>=0,Imp(2*m==2,d>=1)],2*m+d>=3)
    prove("C11_euler_two_occurrences",
          [O(p1==1,p1==2),O(p2==1,p2==2),O(p3==1,p3==2),*no_split],
          N(z.Distinct(y1,y2,y3)))
    prove("C12_without_between_fails",
          [l<=h,u!=v,x!=v,entry(x,v,l,h)],entry(u,v,l,h),True)
    prove("C13_copying_fails",[p1==x,p2==x],y1==y2,True)


def geometry():
    l,h,u,v,a,b,w,d,x,y = I("l h u v a b w d x y")
    first = [l < u,u < h,O(v<l,v>h)]
    prove("G01_exit_has_second_exit",first,
          A(O(btw(l,u,v),btw(h,u,v)),O(N(btw(l,u,v)),N(btw(h,u,v)))))
    prove("G02_double_shortening",
          first+[iv(a,l,h),iv(b,l,h),a!=u,b!=u,btw(a,u,v),N(btw(b,u,v))],
          O(A(b<u,u<a,a<v),A(v<a,a<u,u<b)))
    prove("G03_tail_swap_covers",
          [btw(a,u,v),btw(u,a,b)],
          A(Imp(entry(a,v,l,h),entry(u,v,l,h)),Imp(entry(u,b,l,h),entry(a,b,l,h))))
    prove("G04_open_outside", [u<w,w<v], A(btw(w,u,v),btw(w,v,u),u!=w,v!=w))
    old_tail = z.Int("tail")
    new_tail = If(btw(w,old_tail,v),w,old_tail)
    prove("G05_open_preserves_origin",
          [w!=v,old_tail!=v,entry(new_tail,v,l,h)],entry(old_tail,v,l,h))
    prove("G06_prune_degree", [d>=0,d<=1,d!=0], d==1)
    # Distance along the reversed old cycle to the first reset.
    dist, distp = I("dist distp")
    prove("G07_cycle_backward_step",
          [dist>=1,distp>=0,O(A(dist==1,distp==0),A(dist>1,distp==dist-1))],
          distp<dist)
    old_removed, new_child, root = B("old_removed new_child root")
    prove("G08_single_incoming",
          [old_removed==new_child,Imp(root,N(new_child))],
          If(A(N(root),N(old_removed)),1,0)+If(new_child,1,0)==If(root,0,1))
    # Rank key at v = (depth of its local root, distance to that root)
    # when moved, and (old depth,0) otherwise.
    dv,dp,kv,kp,hv,hp = I("dv dp kv kp hv hp")
    moved, inside, root_moved = B("moved inside root_moved")
    cases = O(A(N(moved),kv==dv,hv==0,dp<dv,kp<=dp),
              A(moved,inside,kv<dv,hv>=2,kp==kv,hp==hv-1),
              A(moved,N(inside),kv<dv,hv==1,dp==kv,
                If(root_moved,kp<dp,A(kp==dp,hp==0))))
    pre = [minv>=0 for minv in (dv,dp,kv,kp,hv,hp)]+[cases]
    less = O(kp<kv,A(kp==kv,hp<hv))
    prove("G09_glue_rank",pre,less)
    # The least-rank unreachable vertex cannot have an unreachable parent.
    reached, reached_p, nonroot = B("reached reached_p nonroot")
    prove("G10_minimum_unreachable",
          [nonroot,Imp(nonroot,less),Imp(reached_p,reached),Imp(N(reached_p),N(less))],
          reached)
    prove("G11_old_depth_alone_fails",pre+[moved,inside],dp<dv,True)
    # Genuine shared roots: strict decrease in first coordinate if root moves.
    prove("G12_nested_root",pre+[moved,N(inside),root_moved],kp<kv)
    prove("G13_non_crossing_interval",
          [l<=h,u<a,a<v,v<b,iv(u,l,h),iv(v,l,h)],iv(a,l,h))
    # Two ordered disjoint pairs, each with at least one endpoint in
    # the other's interval, are alternating in the fixed cut order.
    prove("G14_alternating_endpoints",
          [l<h,u<v,z.Distinct(l,h,u,v),O(iv(l,u,v),iv(h,u,v)),
           O(iv(u,l,h),iv(v,l,h))],
          O(A(l<u,u<h,h<v),A(u<l,l<v,v<h)))


def pricing():
    c, phi, old, new, gain, pay, w, slack, opt, loss, eps, total, g, upper = R(
        "c phi old new gain pay w slack opt loss eps total g upper")
    m,t,k = I("m t k")
    def harm(i):
        return If(i==2,H,If(i==1,Q(1),Q(0)))
    prove("P01_harmonic_drop",[c>=0,m>=1,m<=2,t>=0,t<=m],
          (harm(m)-harm(m-t))*c >= If(m==1,t*c,half*t*c))
    prove("P02_pair_bonus",[c>=0,m==2,t==2], (harm(m)-harm(m-t))*c==t*half*c+half*c)
    prove("P03_new_copy",[c>=0,k>=0,k<=2],harm(k)*c<=H*c)
    prove("P04_normalizing",[c>=0,m>=k,k>=0,m<=2],harm(k)*c<=harm(m)*c)
    prove("P05_sum_induction",[c>=0,m>=1,m<=2,old>=0,old<=phi,phi<=H*old],
          A(old+c<=phi+harm(m)*c,phi+harm(m)*c<=H*(old+c),
            If(m==1,c,half*c)*m==c))
    prove("P06_one_round",[pay>=0,new<=old-w+H*pay,gain==w-H*pay],new<=old-gain)
    prove("P07_argmax_scaling",[gain==w-H*pay],Q("2/3")*gain==Q("2/3")*w-pay)
    # The abstract hypothesis "total >= c-loss-H*pay" is obtained by summation.
    prove("P08_good_gain",[c>=0,opt>=0,eps>0,loss<=eps*c/10,
                           pay<=(1+eps/10)*opt,total>=c-loss-H*pay],
          total>=(1-eps/10)*c-H*(1+eps/10)*opt)
    # All quantities here are arbitrary reals; no integer rounding or sampling.
    size, count = R("size count")
    prove("P09_representatives_stop",
          [size>=1,count>=0,count<=size,g>=0,total<=count*g,size*g<=eps*phi/10],
          total<=eps*phi/10)
    prove("P10_final_ratio",
          [eps>0,eps<=1,opt>=0,c>=0,phi>=c,phi<=H*c,loss<=eps*c/10,
           pay<=(1+eps/10)*opt,total>=c-loss-H*pay,total<=eps*phi/10,
           upper>=0,upper<=c],
          A(1-eps/4>0,(1-eps/4)*c<=H*(1+eps/10)*opt,
            upper<=(H+Q("7/10")*eps)*opt,upper<=(H+eps)*opt))
    prove("P11_zero_opt",[c>=0,c<=phi,phi<=2*opt,opt==0],c==0)
    prove("P12_progress_step",[size>=1,eps>0,eps<=1,opt>0,old>=opt,
                               gain*size>eps*old/10,new<=old-gain],
          (old-new)*size>eps*opt/10)
    # Telescoping additive progress avoids a formal logarithm.
    steps = z.Real("steps")
    prove("P13_progress_induction",
          [size>0,eps>0,opt>0,steps>=0,(phi-old)*size>=steps*eps*opt/10,
           (old-new)*size>eps*opt/10],
          (phi-new)*size>(steps+1)*eps*opt/10)
    prove("P14_total_rounds",[size>0,eps>0,opt>0,steps>=0,phi<=2*opt,new>=opt,
                                (phi-new)*size>=steps*eps*opt/10],steps*eps<=10*size)
    prove("P15_loose_stopping_fails",
          [eps==Q("1/10"),opt==1,c>0,c<=phi,phi<=H*c,total>=c-H*opt,total<=phi/3],
          c<=(H+eps)*opt,True)


def tight():
    t,b,cost,price,n_path,n_star,d,g,phi,singles,arcs,inc,star,ratio = R(
       "t b cost price n_path n_star d g phi singles arcs inc star ratio")
    base=[t>=5,price*t==H*t-1]
    prove("T01_parameters",base,A(price>1,price<H,(t-1)*price>t))
    prove("T02_no_spokes",base+[b>=0,n_path>=b,cost==price*n_path],cost>=price*b)
    prove("T03_spokes_present",base+[b>=0,n_path>=0,n_star>=1,n_path+n_star>=b+1,
                                      cost==price*n_path+n_star],cost>=b+1)
    prove("T04_full_opt",base+[b==t-1,cost==If(b*price<=b+1,b*price,b+1)],cost==t)
    prove("T05_no_positive_exchange",
          base+[b>=0,d>=If(price*b<=b+1,price*b,b+1),g==price*b-H*d],g*t<=-b)
    # For two nonroot adjacent vertices, uniqueness of a singleton-supported arc.
    i,u,v,x,y=I("i u v x y")
    def singleton(head,tail):
        return A(head>=1,head!=tail,O(head==i,head==i-1),
                 Imp(i>1,iv(tail,i-1,i)))
    prove("T06_no_double_singleton",[i>=1,singleton(v,u),singleton(y,x),
                                     N(A(u==y,v==x))],v==y)
    sz,one = I("sz one")
    prove("T07_copy_budget",
          base+[sz>=1,sz<=2,one>=0,one<=1],
          A(one*price+(sz-one)*price/2<=If(sz==1,price,H*price),
            sz*Q("3/4")<=If(sz==1,Q(1),H),Q("3/4")>price/2))
    # The global charge inequality is summed from T06,T07; star counts incidences.
    prove("T08_star_forces_increase",
          base+[arcs==t-1,0<=singles,singles<=arcs,star>=0,
                inc>=2*(arcs-singles),inc>=star,
                phi>=price*singles+price*(inc-star)/2+Q("3/4")*star],
          A(phi>=price*(t-1),Imp(star>0,phi>price*(t-1))))
    prove("T09_gap_rate",base+[ratio*t==price*(t-1)],
          A((H-ratio)*t*t==Q("5/2")*t-1,ratio<H,(H-ratio)*t<Q("5/2")))
    delta = z.Real("delta")
    prove("T10_arbitrary_delta",base+[delta>0,t*delta>Q("5/2"),ratio*t==price*(t-1)],
          ratio>H-delta)
    # Additive count on a partial list of physical link components.
    z0,z1,k,r,e,st = I("z0 z1 k r e st")
    prove("T11_component_sum_step",[z0>=z1,k>=1,r>=0,r<=k-1,e>=k-1+st,st>=0,st<=1],
          z0+e>=z1+r+st)


def dp():
    a,b,s1,s2,covered,seen1,seen2 = B("seen_a seen_b sameTopA sameTopB covered seen1 seen2")
    prove("D01_top_membership",[a==O(seen1,seen2),Imp(seen1,s1),Imp(seen2,s2)],
          a==O(A(seen1,s1),A(seen2,s2)))
    # For a child U and union root v, depth(child)>=depth(v); if v in U,
    # every interval containing U is rooted at an ancestor of v.
    d1,d2=I("d1 d2")
    prove("D02_deepest",[d1>=d2,Imp(seen1,d1<=d2)],Imp(seen1,d1==d2))
    l,h,i,j,x,y=I("l h i j x y")
    prove("D03_hull_test",[l<=h,i<=j,x<=y],
          A(iv(If(l<i,l,i),x,y),iv(If(h>j,h,j),x,y))==
          A(iv(l,x,y),iv(h,x,y),iv(i,x,y),iv(j,x,y)))
    left,right,touch1,touch2=B("left right touch1 touch2")
    prove("D04_exact_restrictions",[Imp(left,touch1),Imp(right,touch2),
              A(left,touch2)==A(right,touch1)],
          A(left==A(O(left,right),touch1),right==A(O(left,right),touch2)))
    w,c1,c2,p1,p2,front=R("w c1 c2 p1 p2 front")
    prove("D05_unique_bill",[x<=i,i<y,iv(j,x,y),w>=0],
        If(iv(j,x,i),w,Q(0))+If(iv(j,i+1,y),w,Q(0))==w)
    prove("D06_closed_penalty",[w>=0,covered==N(b)],
        If(A(covered,a),w,Q(0))+If(A(b,a),w,Q(0))==If(a,w,Q(0)))
    prove("D07_omitting_closed_penalty",[w>0,covered,a],
          c1+c2==c1+c2-If(A(covered,a),w,Q(0)),True)


def run():
    results.clear()
    commands.clear()
    cert()
    geometry()
    pricing()
    tight()
    dp()
    assert len(results)==len({r['id'] for r in results})
    return dict(solver="Z3 "+z.get_version_string(),
                refutations=sum(v["negated_goal"]=="unsat" for v in results),
                negative_controls=sum(v["negated_goal"]=="sat" for v in results),
                all_premises_satisfiable=True, obligations=results)


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--export",type=Path)
    opt=parser.parse_args()
    report = run()
    if opt.export:
        opt.export.mkdir(exist_ok=True,parents=True)
        (opt.export/"obligations.smt2").write_text("\n".join(commands),encoding="utf8")
        (opt.export/"formal_results.json").write_text(json.dumps(report,indent=2),encoding="utf8")
    print(json.dumps({k:v for k,v in report.items() if k!="obligations"}, indent=2))
