"""Optimize spatial stock paths directly. Run with python -B stock_paths.py."""

from collections.abc import Callable
import fractions
import numpy as np
import scipy
import scipy.optimize

import bridge

STOCKS_AND_HORIZONS = (((0.0, 0.0), 1.25), ((1.5, 0.25), 2.5))
INTERVALS = 8
CONTROL_TOL = 1e-6
COST_TOL = 1e-11
GRADIENT_TOL = 1e-12


def stock_objective(
    loads: np.ndarray, damage: np.ndarray, gamma: np.ndarray, caps: np.ndarray,
    outsider_load: np.ndarray, initial_stocks: np.ndarray, horizon: float
) -> tuple[Callable[[np.ndarray], np.number], Callable[[np.ndarray],
                                                       np.ndarray]]:
    """Return the forward stock integral and its discrete adjoint.
    """
    # Name each exact interval coefficient and adjoint component.
    # pylint: disable=too-many-locals
    rho = float(bridge.RHO)
    decay = np.array(bridge.DECAY, dtype=float)
    dt = horizon / INTERVALS
    discount = np.exp(-rho * np.arange(INTERVALS) * dt)
    terminal_slope = np.exp(-rho * horizon) * damage / (rho + decay)
    stock_decay = np.exp(-decay * dt)
    stock_response = -np.expm1(-decay * dt) / decay
    flow_weight = -np.expm1(-rho * dt) / rho
    stock_weight = -np.expm1(-(rho + decay) * dt) / (rho + decay)
    load_weight = (flow_weight - stock_weight) / decay

    def cost(flat_controls: np.ndarray) -> np.number:
        """Integrate discounted flow costs and residual stock damage."""
        controls = flat_controls.reshape(INTERVALS, len(caps))
        stock = initial_stocks
        total = 0.0
        for weight, emissions in zip(discount, controls):
            incoming = outsider_load + loads @ emissions
            abatement = np.sum(gamma * (caps - emissions)**2) / 2
            integrated_stock = stock_weight * stock + load_weight * incoming
            total += weight * (flow_weight * abatement +
                               damage @ integrated_stock)
            stock = stock_decay * stock + stock_response * incoming
        return total + terminal_slope @ stock

    def gradient(flat_controls: np.ndarray) -> np.ndarray:
        """Propagate the stock adjoint backward through each interval."""
        controls = flat_controls.reshape(INTERVALS, len(caps))
        result = np.empty_like(controls)
        costate = terminal_slope
        for step in reversed(range(INTERVALS)):
            weight = discount[step]
            abatement_gradient = weight * flow_weight * gamma * (
                controls[step] - caps)
            incoming_gradient = (weight * load_weight * damage +
                                 stock_response * costate)
            result[step] = abatement_gradient + loads.T @ incoming_gradient
            costate = weight * stock_weight * damage + stock_decay * costate
        return result.ravel()

    return cost, gradient


def solve_case(epsilon: fractions.Fraction, mask: int, stocks: tuple[float,
                                                                     float],
               horizon: float) -> dict[str, object]:
    """Optimize a coalition path and compare with its analytic optimum."""
    # Keep the direct solve and independent error measurements together.
    # pylint: disable=too-many-locals
    group = bridge.members(mask)
    outsiders = bridge.members(bridge.GRAND ^ mask)
    loads = np.array(bridge.transport(epsilon), dtype=float)
    w = np.array(bridge.weights(bridge.transport(epsilon)), dtype=float)
    gamma = np.array(bridge.GAMMA, dtype=float)
    caps = np.array(bridge.CAPS, dtype=float)
    nash = np.maximum(0, caps - np.diag(w) / gamma)
    coalition_damage = np.array(bridge.DAMAGE, dtype=float)[group].sum(axis=0)
    member_caps = caps[group]
    objective, gradient = stock_objective(loads[:, group], coalition_damage,
                                          gamma[group], member_caps,
                                          loads[:, outsiders] @ nash[outsiders],
                                          np.array(stocks), horizon)
    grid = np.arange(INTERVALS * len(group)).reshape(INTERVALS, len(group))
    start = (member_caps * (0.2 + (grid % 7) / 10)).ravel()
    step = 1e-20
    complex_gradient = [
        objective(start + 1j * step * direction).imag / step
        for direction in np.eye(start.size)
    ]
    gradient_error = np.max(np.abs(gradient(start) - complex_gradient))
    result = scipy.optimize.minimize(
        objective,
        start,
        jac=gradient,
        method='L-BFGS-B',
        bounds=[(0, cap) for cap in np.tile(member_caps, INTERVALS)],
        options={
            'ftol': 1e-15,
            'gtol': 1e-11,
            'maxiter': 500,
            'maxls': 80
        })

    # All coalition-control benchmarks enter after the direct solve.
    exact_w = bridge.weights(bridge.transport(epsilon))
    prices = [sum(exact_w[i][j] for i in group) for j in bridge.PLAYERS]
    expected = [
        max(0, bridge.CAPS[j] - prices[j] / bridge.GAMMA[j]) for j in group
    ]
    stationary = nash.copy()
    stationary[group] = np.array(expected, dtype=float)
    abatement = np.sum(gamma[group] * (member_caps - stationary[group])**2) / 2
    flow = abatement + np.array(prices, dtype=float) @ stationary
    rho = float(bridge.RHO)
    initial_cost = (coalition_damage /
                    (rho + np.array(bridge.DECAY, dtype=float))) @ stocks
    expected_cost = initial_cost - np.expm1(-rho * horizon) * flow / rho
    control_error = np.max(
        np.abs(result.x.reshape(INTERVALS, len(group)) - stationary[group]))
    cost_error = abs(result.fun - expected_cost)
    passed = bool(result.success and control_error <= CONTROL_TOL and
                  cost_error <= COST_TOL and gradient_error <= GRADIENT_TOL)
    return {
        'epsilon': epsilon,
        'coalition': ' '.join(str(i + 1) for i in group),
        'stock_1': stocks[0],
        'stock_2': stocks[1],
        'horizon': horizon,
        'intervals': INTERVALS,
        'zero_sources': sum(x == 0 for x in expected),
        'positive_sources': sum(x > 0 for x in expected),
        'direct_cost': result.fun,
        'analytic_cost': expected_cost,
        'cost_abs_error': cost_error,
        'max_emission_error': control_error,
        'max_adjoint_error': gradient_error,
        'iterations': result.nit,
        'optimizer_status': result.status,
        'success': result.success,
        'passed': passed
    }


def main() -> None:
    """Optimize all stock paths and enforce numerical error tolerances."""
    rows = [
        solve_case(epsilon, mask, stocks, horizon)
        for epsilon in bridge.EPSILONS
        for mask in range(1, bridge.GRAND + 1)
        for stocks, horizon in STOCKS_AND_HORIZONS
    ]
    bridge.write_csv('stock_paths.csv', rows)
    print(f"NumPy {np.__version__}, SciPy {scipy.__version__}.")
    failures = sum(not row['passed'] for row in rows)
    mixed = sum(
        row['zero_sources'] > 0 and row['positive_sources'] > 0 for row in rows)
    print(f"{len(rows)} optimizations, {mixed} mixed-control runs, "
          f"{failures} failures.")
    for metric in ('max_emission_error', 'cost_abs_error', 'max_adjoint_error'):
        print(f"{metric} = {max(row[metric] for row in rows):.12g}")
    if failures:
        raise RuntimeError(
            'Numerical stock benchmark failed. Inspect stock_paths.csv.')


if __name__ == '__main__':
    main()
