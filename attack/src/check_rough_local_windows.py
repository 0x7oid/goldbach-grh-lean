"""Replay the pointwise signed margin, dyadic window differences and a target deletion."""
from argparse import ArgumentParser
from math import fsum, gcd, log
import json

from check_clipped_cofactor_rows import coefficients
from check_cofactor_folded_band import detector
from check_rough_balanced_convolution import transform
from check_cofactor_switch_matching import least_factors


def rough_type(m, target, least):
    if m < 2 or least[m]**3 <= target:
        return 0
    if least[m] == m:
        return 1
    other = m // least[m]
    return -1 if least[other] == other else 0


def masses(target, cutoff, coprime_to, powers, least):
    prime = []
    semiprime = []
    for j, p, weight in powers:
        if j >= target:
            break
        if coprime_to % p == 0:
            continue
        kind = rough_type(target-j, cutoff, least)
        if kind == 1:
            prime.append(weight)
        if kind == -1:
            semiprime.append(weight)
    return fsum(prime), fsum(semiprime)


def prefix_in_class(values, stride):
    prefix = values.copy()
    for i in range(stride, len(prefix)):
        prefix[i] += prefix[i-stride]
    return prefix


def test_target(n, stride, depth):
    if n % 2 or stride % 2 or stride < 2 or depth < 2 or depth & (depth-1):
        raise ValueError("use an even target, even positive stride and a power-of-two depth >=2")
    radius = depth*stride
    if radius >= n//2:
        raise ValueError("window is too wide for this test")
    limit = n+radius
    least = least_factors(limit)
    powers = []
    for p in range(2, limit+1):
        if least[p] == p:
            j = p
            while j <= limit:
                powers.append((j, p, log(p)))
                j *= p
    powers.sort()
    # At the center F(n) uses one left record per m, with the original cube cutoff.
    removed = [0.0]*(limit+1)
    retained = []
    for j, p, weight in powers:
        if j < n and n % p and rough_type(n-j, n, least) == 1:
            removed[j] = weight
        else:
            retained.append((j, p, weight))
    fixed = [0.0]*(2*depth-1)
    modified = fixed.copy()
    moving = []
    for k in range(1-depth, depth):
        t = n+k*stride
        p, s = masses(t, n, n, powers, least)
        fixed[k+depth-1] = 7*p-s
        p, s = masses(t, n, n, retained, least)
        modified[k+depth-1] = 7*p-s
        moving.append(masses(t, t, t, powers, least))
    center_p, center_s = moving[depth-1]
    ratio = (center_s-center_p)/(center_p+center_s)
    controls = detector(n)
    assert abs(controls[0]-ratio) < 1e-11 and controls[1:] == [1., -1.]

    def triangular(s, shifts):
        return fsum((s-abs(k))*shifts[depth-1+k] for k in range(1-s, s))/(s*s)

    # Place y=0 at 'padding'. Both A(y+iW) and L(n-y-iW) run forward in y.
    padding = 3*radius
    size = n+2*padding+1
    left = [0.0]*size
    right = [0.0]*size
    for m in range(2, limit+1):
        kind = rough_type(m, n, least)
        left[padding+m] = 7. if kind == 1 else float(kind)
    for j, p, weight in powers:
        if n % p:
            right[padding+n-j] = weight
    ls = prefix_in_class(left, stride)
    rs = prefix_in_class(right, stride)
    scale = 1
    details = []
    while scale < depth:
        length = scale*stride
        # i is one stride before y. Taking the second difference gives the
        # difference of the two adjacent length-scale sums in that residue class.
        total = fsum((2*ls[i+length]-ls[i]-ls[i+2*length]) *
                     (2*rs[i+length]-rs[i]-rs[i+2*length])
                     for i in range(size-2*length))/(4*scale**2)
        assert abs(total-(triangular(scale, fixed)-triangular(2*scale, fixed))) < 1e-7*n
        details.append(total)
        scale *= 2
    coarse = triangular(depth, fixed)
    assert abs(coarse+fsum(details)-(7*center_p-center_s)) < 1e-7*n
    assert abs(fsum(removed)-center_p) < 1e-8*n
    modified_p, modified_s = masses(n, n, n, retained, least)
    assert modified_p == 0 and modified_s == center_s and center_s > 0
    # Numerical total variance of the nonnegative deleted mass in stride classes.
    # Starts y=0,...,n-1, endpoints beyond n padded by zero.
    row_sums = [0.0]*stride
    square_sum = 0.
    energy = 0.
    for y in range(n-1, -1, -1):
        j = y+1
        residue = j % stride
        old = row_sums[residue]
        row_sums[residue] += removed[j]
        if j+radius <= n:
            row_sums[residue] -= removed[j+radius]
        square_sum += (row_sums[residue]-old)*(row_sums[residue]+old)
        energy += square_sum
    if n < 10000:
        brute = fsum(fsum(removed[j] for j in range(y+1,min(n,y+radius)+1)
                          if j % stride == u)**2 for y in range(n) for u in range(stride))
        assert abs(brute-energy) < 1e-7*max(1, energy)
    unit = n/log(n)
    return dict(n=n, stride=stride, steps=depth, issue_ratios=controls,
                moving_window_mass_ratio=sum(s-p for p,s in moving)/sum(s+p for p,s in moving),
                positive_margins=sum(7*p>s for p,s in moving), targets=len(moving),
                coarse=coarse/unit, dyadic_details=[v/unit for v in details],
                center=(7*center_p-center_s)/unit, deleted_complement_values=sum(v>0 for v in removed),
                deleted_variance_over_nhlog2=energy/(n*radius*log(n)**2),
                erased_prime_mass=modified_p, surviving_semiprime_mass=modified_s,
                modified_coarse=triangular(depth, modified)/unit,
                modified_center=(7*modified_p-modified_s)/unit)


def test_ramanujan(n, cutoff):
    """Compute the model and error at the same center using direct and Fourier sums."""
    if cutoff < 1 or cutoff**3 >= n or n%2:
        raise ValueError("need an even center with 1 <= Q < its cube root")
    limit = n+128
    least = least_factors(limit)
    mu = coefficients(cutoff)[0]
    phi = [sum(gcd(a,q)==1 for a in range(q)) for q in range(1, cutoff+1)]
    model = [0.]*(limit+1)
    singular = [0.]*(limit+1)
    for q in range(1, cutoff+1):
        if mu[q]==0:
            continue
        ram = [sum(d*mu[q//d] for d in range(1,q+1) if q%d==0 and v%d==0)
               for v in range(q)]
        for j in range(1, limit+1):
            model[j] += mu[q]*ram[j%q]/phi[q-1]
            singular[j] += ram[j%q]/phi[q-1]**2
    lam = [0.]*(limit+1)
    for p in range(2, limit+1):
        if least[p]==p:
            v = p
            while v <= limit:
                lam[v] = log(p)
                v *= p
    margin = [0.]*(limit+1)
    for m in range(2, limit+1):
        kind = rough_type(m,n,least)
        margin[m] = 7. if kind==1 else float(kind)
    size = 1 << (2*limit).bit_length()
    residual = [a-b for a,b in zip(lam,model)]
    hats = [transform(row+[0.]*(size-len(row))) for row in (residual,margin)]
    conv = transform([a*b for a,b in zip(*hats)], inverse=True)
    window = range(n-64, n+65, 2)
    for t in (min(window), n, max(window)):
        direct = fsum(margin[t-j]*residual[j] for j in range(1,t))
        assert abs(direct-conv[t]) < 1e-7*n
    assert min(singular[t] for t in window) > 0
    actual = fsum(margin[n-j]*lam[j] for j in range(1,n) if gcd(j,n)==1)
    coprime_loss = fsum(margin[n-j]*lam[j] for j in range(1,n) if gcd(j,n)>1)
    model_center = fsum(margin[n-j]*model[j] for j in range(1,n))
    assert abs(model_center+conv[n]-coprime_loss-actual)<1e-7*n
    return dict(n=n,Q=cutoff,minimum_series=min(singular[t] for t in window),
                center_series=singular[n],model_margin=model_center,actual_margin=actual,
                residual_center=conv[n].real,coprime_correction=coprime_loss,
                residual_rms_even=(fsum(abs(conv[t])**2 for t in window)/len(window))**.5,
                issue_ratios=detector(n))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("targets", type=int, nargs="+")
    cli.add_argument("--stride", type=int, default=2)
    cli.add_argument("--steps", type=int, default=32)
    cli.add_argument("--ramanujan", type=int, metavar="Q")
    args = cli.parse_args()
    for target in args.targets:
        result = (test_ramanujan(target, args.ramanujan) if args.ramanujan is not None
                  else test_target(target, args.stride, args.steps))
        print(json.dumps(result), flush=True)
